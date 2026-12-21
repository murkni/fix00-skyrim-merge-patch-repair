using System.Buffers.Binary;
using System.Text;
using Mutagen.Bethesda.Plugins;
using Mutagen.Bethesda.Plugins.Records;
using Mutagen.Bethesda.Plugins.Binary.Parameters;
using System.Reflection;
using Mutagen.Bethesda.Skyrim;

// Repairs local merge patches whose override records were written with top formid
// byte 0x00. Phase 1 (byte surgery): reindex record headers to owning master
// (masterPos+1), remove earlier same-(sig,id24) dups, fix enclosing GRUP sizes.
// Phase 2 (Mutagen): load the fixed-bytes file, exchange residual internal links,
// save. Files with nothing to fix are copied byte-for-byte.

Console.SetOut(new StreamWriter(Console.OpenStandardOutput()) { AutoFlush = true });

if (args.Length > 0 && args[0] == "--nsprobe")
{
    Assembly.Load("Mutagen.Bethesda.Skyrim");
    var t = typeof(BinaryWriteParameters);
    Console.WriteLine("BWP " + t.FullName + " isRecord=" + t.IsValueType);
    return 0;
}

string? patchPath = null, dataDir = null, outPath = null;
for (int i = 0; i < args.Length - 1; i++)
    switch (args[i])
    {
        case "--patch": patchPath = args[++i]; break;
        case "--data": dataDir = args[++i]; break;
        case "--out": outPath = args[++i]; break;
    }
if (patchPath is null || dataDir is null) { Console.WriteLine("usage: --patch f --data dir [--out f]"); return 1; }
patchPath = Path.GetFullPath(patchPath);
dataDir = Path.GetFullPath(dataDir);
// --out is a FOLDER: output name must equal the plugin filename (load order).
outPath = outPath is null ? patchPath : Path.Combine(Path.GetFullPath(outPath), Path.GetFileName(patchPath));
Directory.CreateDirectory(Path.GetDirectoryName(outPath)!);

var patchKey = ModKey.FromFileName(Path.GetFileName(patchPath));

// ---- file model (AE 1.6 layout: rec header 24B, end=p+24+size; GRUP children@+24,
// end=p+size or p+8+size; formid@+12; TES4 extent via subrecord scan) ----
static bool IsTag(byte[] d, int p) =>
    p + 4 <= d.Length && d[p] >= (byte)'A' && d[p] <= (byte)'Z' && d[p + 1] >= (byte)'A' && d[p + 1] <= (byte)'Z'
    && d[p + 2] >= (byte)'A' && d[p + 2] <= (byte)'Z'
    && (d[p + 3] >= (byte)'A' && d[p + 3] <= (byte)'Z' || d[p + 3] == (byte)'_');

static bool TagEq(byte[] d, int p, string t) =>
    p + 4 <= d.Length && d[p] == t[0] && d[p + 1] == t[1] && d[p + 2] == t[2] && d[p + 3] == t[3];

static int FindAscii(byte[] d, string pat, int from, int to)
{
    var b = Encoding.ASCII.GetBytes(pat);
    for (int i = from; i + b.Length <= to && i + b.Length <= d.Length; i++)
    {
        bool ok = true;
        for (int k = 0; k < b.Length; k++) if (d[i + k] != b[k]) { ok = false; break; }
        if (ok) return i;
    }
    return -1;
}

static string[] Subs() => new[] { "HEDR", "CNAM", "SNAM", "MAST", "ONAM", "DNAM", "INTV", "INCC", "ITXT", "FLTR", "DATA", "MOD2", "CFIT" };

static bool Boundary(byte[] d, int p) =>
    p == d.Length || IsTag(d, p) || TagEq(d, p, "GRUP");

// TES4 extent: the header size field is reliable in every file checked
// (p+24+size lands on a valid record/GRUP boundary or EOF); subs walk is fallback.
static int Tes4End(byte[] d, int p)
{
    int size = BinaryPrimitives.ReadInt32LittleEndian(d.AsSpan(p + 4));
    if (size > 0 && Boundary(d, p + 24 + size)) return p + 24 + size;
    int q = FindAscii(d, "HEDR", p + 24, Math.Min(p + 400, d.Length));
    if (q < 0) return p + 24 + Math.Max(size, 0);
    while (q + 6 <= d.Length)
    {
        string tag = Encoding.ASCII.GetString(d, q, 4);
        if (!Subs().Contains(tag)) break;
        int ln = tag == "HEDR" ? 12 : BinaryPrimitives.ReadUInt16LittleEndian(d.AsSpan(q + 4));
        q += 6 + ln;
    }
    return q > p + 24 ? q : p + 24 + size;
}

(List<Rec>, Grp) ParseTree(string file)
{
    var d = File.ReadAllBytes(file);
    var all = new List<Rec>();
    var root = new Grp { P = 0, End = d.Length };
    Walk(d, 0, d.Length, root, all);
    return (all, root);

    void Walk(byte[] d, int start, int end, Grp parent, List<Rec> sink)
    {
        int p = start;
        while (p + 24 <= end)
        {
            string tag = Encoding.ASCII.GetString(d, p, 4);
            int size = BinaryPrimitives.ReadInt32LittleEndian(d.AsSpan(p + 4));
            if (size < 0) break;
            if (tag == "TES4")
            {
                p = Tes4End(d, p);
            }
            else if (tag == "GRUP")
            {
                // SE GRUP size includes its own 24-byte header: end = p + size
                int ge = Math.Min(p + size, end);
                var g = new Grp { P = p, End = ge };
                parent.Kids.Add(g);
                Walk(d, p + 24, ge, g, sink);
                p = ge;
            }
            else if (IsTag(d, p))
            {
                var r = new Rec
                {
                    Sig = tag,
                    Formid = BinaryPrimitives.ReadUInt32LittleEndian(d.AsSpan(p + 12)),
                    Flags = BinaryPrimitives.ReadUInt32LittleEndian(d.AsSpan(p + 8)),
                    P = p,
                    End = Math.Min(p + 24 + size, end),
                };
                parent.Kids.Add(r);
                sink.Add(r);
                p = r.End;
            }
            else break;
        }
    }
}

List<string> HeaderMasters(string file)
{
    var d = File.ReadAllBytes(file);
    var ms = new List<string>();
    int p = FindAscii(d, "HEDR", 12, Math.Min(200, d.Length));
    if (p < 0) return ms;
    while (p + 6 <= d.Length)
    {
        string tag = Encoding.ASCII.GetString(d, p, 4);
        if (!Subs().Contains(tag)) break;
        int ln = tag == "HEDR" ? 12 : BinaryPrimitives.ReadUInt16LittleEndian(d.AsSpan(p + 4));
        if (tag == "MAST")
        {
            int z = p + 6;
            while (z < p + 6 + ln && d[z] != 0) z++;
            ms.Add(Encoding.ASCII.GetString(d, p + 6, z - (p + 6)));
        }
        p += 6 + ln;
    }
    return ms;
}

// ---- masters + owner index ----
var masterNames = HeaderMasters(patchPath);
var masterKeys = new List<ModKey>();
var masterSets = new List<HashSet<(string, uint)>>();
foreach (var mn in masterNames)
{
    if (!ModKey.TryFromNameAndExtension(mn, out var mk)) { Console.WriteLine("BAD MASTER NAME " + mn); return 2; }
    var fp = Path.Combine(dataDir, mn);
    if (!File.Exists(fp)) { Console.WriteLine("MISSING MASTER FILE " + mn + " in " + dataDir); return 2; }
    var set = new HashSet<(string, uint)>();
    var mrecs = ParseTree(fp).Item1;
    foreach (var r in mrecs) set.Add((r.Sig, r.Formid & 0xFFFFFF));
    Console.WriteLine($"master {mn}: records={mrecs.Count} keys={set.Count}");
    masterKeys.Add(mk);
    masterSets.Add(set);
}
Console.WriteLine($"patch={patchKey.FileName} masters={masterKeys.Count} data={dataDir}");

// ---- classify patch records ----
var (recs, tree) = ParseTree(patchPath);
var zero = recs.Where(r => (r.Formid >> 24) == 0).ToList();
Console.WriteLine($"records={recs.Count} zero-prefixed={zero.Count}");

// dup: same (sig,id24) zero-prefixed -> keep LAST occurrence
var dupDrop = new HashSet<Rec>();
{
    var seen = new HashSet<(string, uint)>();
    for (int i = zero.Count - 1; i >= 0; i--)
        if (!seen.Add((zero[i].Sig, zero[i].Formid & 0xFFFFFF))) dupDrop.Add(zero[i]);
}
foreach (var dd in dupDrop) Console.WriteLine($"  dup drop {dd.Sig} {dd.Formid:x8} @{dd.P}");

// owners: DEFINING master = lowest-index master containing (sig, id24); a later
// master's record with same key is only an override. Records whose current top
// byte points to a master that lacks (sig,id24) (incl. 00) are reindexed.
var remap = new Dictionary<uint, (string ownerModName, byte prefix, byte oldTop, string sig)>();
int nNew = 0, nMis = 0;
foreach (var r in recs)
{
    byte top = (byte)(r.Formid >> 24);
    uint id = r.Formid & 0xFFFFFF;
    bool broken = top == 0
        || top > masterSets.Count
        || !masterSets[top - 1].Contains((r.Sig, id));
    if (dupDrop.Contains(r)) continue;
    if (!broken) continue;
    int owner = -1;
    for (int mi = 0; mi < masterSets.Count; mi++)
        if (masterSets[mi].Contains((r.Sig, id))) { owner = mi; break; }
    if (owner < 0) { if (top == 0) nNew++; else Console.WriteLine($"  WARN unresolvable {r.Sig} 0x{r.Formid:x8} kept"); continue; }
    remap[id] = (masterNames[owner], (byte)(owner + 1), top, r.Sig);
    if (top != 0) nMis++;
}
Console.WriteLine($"to-reindex={remap.Count} (zero={remap.Count - nMis} bad-prefix={nMis}) kept-new={nNew} dups={dupDrop.Count}");
foreach (var r in recs)
    if (!dupDrop.Contains(r) && remap.TryGetValue(r.Formid & 0xFFFFFF, out var ow) && (r.Formid >> 24) == ow.oldTop)
        Console.WriteLine($"  reindex {r.Sig} 0x{r.Formid:x8} -> 0x{((uint)ow.prefix << 24 | (r.Formid & 0xFFFFFF)):x8} owner={ow.ownerModName}");

if (remap.Count == 0 && dupDrop.Count == 0)
{
    if (Path.GetFullPath(outPath) != patchPath) File.Copy(patchPath, outPath, true);
    Console.WriteLine("CLEAN: copied byte-identical");
    return 0;
}

// ---- phase 1: byte surgery ----
var src = File.ReadAllBytes(patchPath);
var removedBytes = new Dictionary<Grp, int>();
Collect(tree);
int Collect(Grp g)
{
    int removed = 0;
    foreach (var k in g.Kids)
        if (k is Grp sg) removed += Collect(sg);
        else if (k is Rec r && dupDrop.Contains(r)) removed += r.End - r.P;
    removedBytes[g] = removed;
    return removed;
}

var ms2 = new MemoryStream();
void Emit(Grp g)
{
    // write group header (size field corrected by removed bytes within), then children
    if (g.P != 0)
    {
        var hdr = new byte[24];
        Array.Copy(src, g.P, hdr, 0, 24);
        int origSizeField = BinaryPrimitives.ReadInt32LittleEndian(src.AsSpan(g.P + 4));
        BinaryPrimitives.WriteInt32LittleEndian(hdr.AsSpan(4), origSizeField - removedBytes[g]);
        ms2.Write(hdr);
    }
    foreach (var k in g.Kids)
    {
        if (k is Rec r)
        {
            if (dupDrop.Contains(r)) continue;
            int len = r.End - r.P;
            var buf = new byte[len];
            Array.Copy(src, r.P, buf, 0, len);
            if (remap.TryGetValue(r.Formid & 0xFFFFFF, out var ow) && (r.Formid >> 24) == ow.oldTop && r.Sig == ow.sig)
                buf[15] = ow.prefix;
            ms2.Write(buf);
        }
        else if (k is Grp sg) Emit(sg);
    }
}
ms2.Write(src, 0, Tes4End(src, 0));
foreach (var k in tree.Kids)
{
    if (k is Rec r)
    {
        if (dupDrop.Contains(r)) continue;
        int len = r.End - r.P;
        var buf = new byte[len];
        Array.Copy(src, r.P, buf, 0, len);
        if (remap.TryGetValue(r.Formid & 0xFFFFFF, out var ow) && (r.Formid >> 24) == ow.oldTop && r.Sig == ow.sig)
            buf[15] = ow.prefix;
        ms2.Write(buf);
    }
    else if (k is Grp sg) Emit(sg);
}
var fixedBytes = ms2.ToArray();
Directory.CreateDirectory(Path.GetDirectoryName(outPath)!);

// ---- phase 2: byte-level link exchange ----
// After phase 1 every reindexed record header carries its owner prefix, so any
// remaining (id24, invalid-top) LE formid below the TES4 block is an internal
// link. Valid tops that also resolve to this form (later masters overriding it)
// are left alone. Compressed record bodies are NOT scanned: their bytes are
// zlib streams; those links go through a Mutagen pass.
int topStart = Tes4End(src, 0);
File.WriteAllBytes(outPath, fixedBytes); // phase-1 result on disk, then link pass edits it in place
var compressedSpans = ParseTree(outPath).Item1
    .Where(r => (r.Flags & 0x00040000) != 0 && r.P >= topStart)
    .Select(r => (From: r.P + 24, To: r.End))
    .ToList();
bool InCompressed(int i) => compressedSpans.Any(s => i >= s.From && i + 4 <= s.To);
bool TopInvalid(byte sigTop, uint id, byte top, string sig) =>
    top != sigTop && (top == 0 || top > masterSets.Count || !masterSets[top - 1].Contains((sig, id)));

int linkSwaps = 0, compressedSkipped = 0;
foreach (var (id, ow) in remap)
{
    byte[] pat = [(byte)(id & 0xFF), (byte)((id >> 8) & 0xFF), (byte)((id >> 16) & 0xFF), 0];
    for (byte top = 0; top <= masterKeys.Count; top++)
    {
        if (!TopInvalid(ow.prefix, id, top, ow.sig)) continue;
        pat[3] = top;
        for (int i = topStart; i + 4 <= fixedBytes.Length; i++)
            if (fixedBytes[i] == pat[0] && fixedBytes[i + 1] == pat[1] && fixedBytes[i + 2] == pat[2] && fixedBytes[i + 3] == pat[3])
            {
                if (InCompressed(i)) { compressedSkipped++; continue; }
                fixedBytes[i + 3] = ow.prefix;
                linkSwaps++;
                if (linkSwaps <= 40) Console.WriteLine($"  link swap id={id:x6} top {top:x2}->{ow.prefix:x2} @{i}");
            }
    }
}
Console.WriteLine($"phase2 links exchanged: {linkSwaps}, in-compressed skipped: {compressedSkipped}");
if (linkSwaps > 0) File.WriteAllBytes(outPath, fixedBytes);
Console.WriteLine($"saved {outPath} (len {src.Length} -> {fixedBytes.Length})");

if (compressedSkipped > 0)
{
    // Mutagen pass ONLY for compressed files: exchange links inside zlib bodies.
    var cpatch = SkyrimMod.Create(SkyrimRelease.SkyrimSE)
        .FromPath(new ModPath(outPath))
        .WithDataFolder(new Noggog.DirectoryPath(dataDir))
        .Mutable()
        .Construct();
    var linkRemap = new Dictionary<FormKey, FormKey>();
    foreach (var (id, ow) in remap)
    {
        var ownerKey = masterKeys[masterNames.IndexOf(ow.ownerModName)];
        linkRemap[new FormKey(patchKey, id)] = new FormKey(ownerKey, id);
    }
    cpatch.RemapLinks(linkRemap);
    cpatch.WriteToBinary(new Noggog.FilePath(outPath), BinaryWriteParameters.Default);
    Console.WriteLine($"phase2b Mutagen compressed-link pass written ({linkRemap.Count} keys)");
}

// ---- verify: raw rescan + independent Mutagen load ----
fixedBytes = File.ReadAllBytes(outPath);
int bad = 0, residualLinks = 0;
var outRecs = ParseTree(outPath).Item1;
var outSpans = outRecs.Where(r => (r.Flags & 0x00040000) != 0).Select(r => (From: r.P + 24, To: r.End)).ToList();
foreach (var r in outRecs)
    if (remap.TryGetValue(r.Formid & 0xFFFFFF, out var ow) && (r.Formid >> 24) != ow.prefix) bad++;
foreach (var (id, ow) in remap)
    for (byte top = 0; top < ow.prefix; top++)
    {
        if (!TopInvalid(ow.prefix, id, top, ow.sig)) continue;
        byte[] pat = [(byte)(id & 0xFF), (byte)((id >> 8) & 0xFF), (byte)((id >> 16) & 0xFF), top];
        for (int i = topStart; i + 4 <= fixedBytes.Length; i++)
            if (fixedBytes[i] == pat[0] && fixedBytes[i + 1] == pat[1] && fixedBytes[i + 2] == pat[2] && fixedBytes[i + 3] == pat[3]
                && !outSpans.Any(s => i >= s.From && i + 4 <= s.To)) residualLinks++;
    }
Console.WriteLine(bad == 0 && residualLinks == 0
    ? $"VERIFY: all reindexed ids carry owner prefix; no residual bad-top links ({compressedSkipped} in compressed, delegated to Mutagen)"
    : $"VERIFY FAIL: {bad} records mis-prefixed, {residualLinks} residual links");

var vpatch = SkyrimMod.Create(SkyrimRelease.SkyrimSE)
    .FromPath(new ModPath(outPath))
    .WithDataFolder(new Noggog.DirectoryPath(dataDir))
    .Construct();
int patchOwned = 0, total = 0;
foreach (var r in vpatch.EnumerateMajorRecords())
{
    total++;
    if (total <= 20) Console.WriteLine($"  key {r.FormKey} {r.GetType().Name}");
    if (r.FormKey.ModKey == patchKey) patchOwned++;
}
Console.WriteLine($"MUTAGEN LOAD OK: records={total} patch-owned={patchOwned} (kept-new={nNew})");
return 0;

class Rec { public string Sig = ""; public uint Formid; public uint Flags; public int P; public int End; }
class Grp { public int P; public int End; public List<object> Kids = new(); } // Rec or Grp

