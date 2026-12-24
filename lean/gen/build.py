"""Writes the six Lean files of the folder above from the parts in this folder and the data files.

Usage: python -I build.py [data folder] [file ...]
The data folder holds eight_bodies.json, nine_bodies.json, nine_bodies_cut.json and slices.json; the default is
the folder `data` beside the folder of the Lean files. A file is one of the names in FILES; without a name all
six are written."""
import json, os, sys
from fractions import Fraction as F
from math import lcm
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import data

HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.dirname(HERE)
FILES = ["Lock8", "Lock9", "NoFiveLock", "Isolates", "Slices", "LockEveryN"]
ARGS = sys.argv[1:]
W = ARGS.pop(0) if ARGS and ARGS[0] not in FILES else os.path.join(os.path.dirname(OUT), "data")
ONLY = ARGS
if set(ONLY) - set(FILES): sys.exit("unknown file name: " + ", ".join(sorted(set(ONLY) - set(FILES))))
if not os.path.isfile(os.path.join(W, "slices.json")): sys.exit("no data files found; give their folder as the first argument")


def part(n): return open(os.path.join(HERE, n + ".lean"), encoding="utf8").read().rstrip() + "\n"


def write(name, doc, parts, axioms):
    if ONLY and name not in ONLY: return
    t = "import Mathlib\n\n/-!\n" + doc + "\n-/\n" + part("head").split("import Mathlib", 1)[1].rstrip() + "\n\n"
    t += "\n".join(parts) + "\nend GF96\n\n" + "".join(f"#print axioms GF96.{a}\n" for a in axioms)
    open(os.path.join(OUT, name + ".lean"), "w", encoding="utf8", newline="\n").write(t)
    print(name + ".lean", len(t), "bytes")


def lockthm(tag, n, doc):
    return (f"/-- **{doc}** -/\ntheorem lock{tag} : IsLock (bodies planes{tag} {n}) :=\n"
            f"  isLock_of_checks (n := {n-1}) (I := inner{tag}) (C := certs{tag}) (by decide +kernel) (by decide +kernel) splits{tag}\n")


def slice_data():
    d = json.load(open(os.path.join(W, "slices.json"))); b = json.load(open(os.path.join(W, "nine_bodies_cut.json")))
    K = d["K"]; assert K == 1 and d["F"] == [45, -357, -428] and d["h"] == 65 and d["neighbours"] == [4, 6, 8]
    L = data.bodies({k: v for k, v in b.items() if k != "cuts"}); s = "/-! ### The slice -/\n\n"; rep = {}
    f = [F(0)]*3; m = [F(0)]*3
    for t, j in enumerate(d["neighbours"]):
        Q = [F(x) for x in d["marks"][str(j)]]; w = lcm(*[x.denominator for x in Q]); X = [int(x*w) for x in Q]
        k = j - 1; h = L[K][k]; g = L[j][K]; wt = F(d["weights"][str(j)])
        assert g == tuple(-x for x in h) and data.dot(h[:3], Q) == h[3] and data.dot(d["F"], Q) == 65 and wt > 0
        assert all(data.dot(q[:3], Q) < q[3] for q in L[K] if q != h) and all(data.dot(q[:3], Q) < q[3] for q in L[j] if q != g)
        N = [-x for x in h[:3]]; f = [a + wt*x for a, x in zip(f, N)]; m = [a + wt*x for a, x in zip(m, data.cr(Q, N))]
        s += f"/-- The mark of the slab below body 1 with body {j}. -/\ndef sliceRow{t} : Row :=\n  {data.tup((K, j, k, w, *X))}\n\n"
        rep[f"SLICEPLANE{t}"] = "(" + data.tup(h) + " : HS)"; rep[f"SLICEW{t}"] = str(wt).replace("/", " / ")
    p = [F(x + 65*y, data.dot(d["F"], d["F"])) for x, y in zip(data.cr(d["F"], m), d["F"])]; w = lcm(*[x.denominator for x in p])
    assert f == d["F"] and m == list(data.cr(p, d["F"])) and data.dot(d["F"], p) == 65 and all(data.dot(q[:3], p) < q[3] for q in L[K])
    s += "def sliceRows : List Row := [sliceRow0, sliceRow1, sliceRow2]\n\n"
    s += "/-- The point of the cut where the slab meets the body above: `(w, x, y, z)` for `(x, y, z) / w`. -/\n"
    s += "def slicePoint : ℤ × ℤ × ℤ × ℤ :=\n  " + data.par((w, *[int(x*w) for x in p])) + "\n"
    return s, rep


def main():
    base = [part("common"), part("basic")]
    p8 = lambda: os.path.join(W, "eight_bodies.json")
    conv = ("List `i` of the planes holds, for the other bodies `j` in increasing order, the half-space of body `i`\n"
            "bounded by the common plane of the pair; list `i` and list `j` hold opposite half-spaces.")
    d8 = lambda: data.lean_data(p8(), "8", "The half-spaces `(a, b, c, h)`, for `a x + b y + c z ≤ h`, of the eight bodies.")[0]
    t8 = lockthm("8", 8, "The eight polytopes form a lock.")
    if not ONLY or "Lock8" in ONLY:
        write("Lock8", "# Eight convex bodies that two hands cannot take apart\n\nEight explicit polytopes, cut out by one integer plane for each pair, such that each of the 127 splits\n"
              "into two non-empty groups has a certificate. " + conv, base + [part("bridge"), "/-! ## The eight bodies -/\n", d8(), t8],
              ["isLock_of_checks", "lock8"])
    if not ONLY or "Lock9" in ONLY:
        write("Lock9", "# A lock of nine convex bodies\n\nNine explicit polytopes, cut out by one integer plane for each pair, such that each of the 255 splits\n"
              "into two non-empty groups has a certificate. " + conv, base + [part("bridge"), "/-! ## The nine bodies -/\n",
              data.lean_data(os.path.join(W, "nine_bodies.json"), "9", "The half-spaces `(a, b, c, h)`, for `a x + b y + c z ≤ h`, of the nine bodies.")[0],
              lockthm("9", 9, "The nine polytopes form a lock.")], ["isLock_of_checks", "lock9"])
    write("NoFiveLock", "# Five convex bodies never form a lock\n\nAmong five bodies some single body has no force balance: no weights on its contact normals that sum to\nzero while the normals span 3-space.",
          base + [part(x) for x in ("five", "five2", "five3", "five4")], ["no_five_setting", "no_five_balanced_sets", "no_five_balanced", "no_five_lock"])
    write("Isolates", "# A certificate isolates a group\n\nFirst order: a split with a certificate has no first-order motion. Finite: near the identity no rigid\n"
          "placement of the group except the identity keeps the interiors disjoint, and no continuous rigid motion starts.",
          base + [part("isolates")], ["certificate_isolates_first_order", "certificate_isolates", "no_continuous_motion"])
    write("Slices", "# Slices\n\nFrom a lock with a suitable cut body, locks with any number of further bodies.", base + [part("slices")], ["slices"])
    if not ONLY or "LockEveryN" in ONLY:
        fn = os.path.join(W, "nine_bodies_cut.json"); b = json.load(open(fn)); w9 = json.load(open(os.path.join(W, "nine_bodies.json")))
        assert b["planes"] == w9["planes"] and b["cuts"] == [[1, -45, 357, 428, -65]]
        t, L = data.lean_data(fn, "9c", "The nine bodies with body 1 cut: its last half-space is `45 x - 357 y - 428 z ≥ 65`.")
        t = t.replace("inner9c", "inner9").replace("cert9c_", "cert9_").replace("certs9c", "certs9").replace("block9c_", "block9_").replace("check9c_", "check9_").replace("splits9c", "splits9")
        U = [H[:8] for H in L]
        u = "/-- The half-spaces `(a, b, c, h)`, for `a x + b y + c z ≤ h`, of the nine bodies. -/\ndef planes9 : List (List HS) :=\n  [" + \
            ",\n   ".join("[" + ", ".join(data.tup(h) for h in H) + "]" for H in U) + "]\n"
        s, rep = slice_data(); e = part("everyn")
        for k, v in rep.items(): e = e.replace(k, v)
        write("LockEveryN", "# A lock of every size from 8 on\n\nThe eight bodies for n = 8; for n = 9 + m nine bodies, one of them cut, and m slabs of the part cut off.\n" + conv,
              base + [part("bridge"), part("slices"), "/-! ## The eight bodies -/\n", d8(), t8, "/-! ## The nine bodies -/\n", u, t, s, e],
              ["slices", "lock8", "lock9_cut", "lock_nine_add", "lock_every_n"])


main()
