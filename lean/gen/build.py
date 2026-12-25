"""Writes the eight Lean files of the folder above from the parts in this folder and the data files.

Usage: python -I build.py [data folder] [file ...]
The data folder holds eight_bodies.json, nine_bodies.json, nine_bodies_cut.json and slices.json; the default is
the folder `data` beside the folder of the Lean files. A file is one of the names in FILES; without a name all
eight are written."""
import json, os, sys
from fractions import Fraction as F
from math import lcm
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import data

HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.dirname(HERE)
FILES = ["Lock8", "Lock9", "NoFiveLock", "Isolates", "Slices", "LockEveryN", "FourPairs", "Touching"]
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
    s += "def slicePoint : ℤ × ℤ × ℤ × ℤ :=\n  " + data.par((w, *[int(x*w) for x in p])) + "\n\n"
    # the explicit depth s0: the marks lowered by s0, and the four corners of the square
    s0 = F(d["s0"]); assert s0 == F(65, 256); md = [F(0)]*3
    for t, j in enumerate(d["neighbours"]):
        Q = [F(x) for x in d["marks"][str(j)]]; v = [F(x) for x in d["shift"][str(j)]]; k = j - 1; h = L[K][k]; g = L[j][K]
        assert data.dot(h[:3], v) == 0 and data.dot(d["F"], v) == 1
        D = [a - s0*b for a, b in zip(Q, v)]; w = lcm(*[x.denominator for x in D]); X = [int(x*w) for x in D]
        assert data.dot(h[:3], D) == h[3] and data.dot(d["F"], D) == 65 - s0
        assert all(data.dot(q[:3], D) < q[3] for q in L[K] if q != h) and all(data.dot(q[:3], D) < q[3] for q in L[j] if q != g)
        md = [a + F(d["weights"][str(j)])*x for a, x in zip(md, data.cr(D, [-x for x in h[:3]]))]
        s += f"/-- The mark with body {j} lowered by the depth 65/256. -/\ndef sliceRowD{t} : Row :=\n  {data.tup((K, j, k, w, *X))}\n\n"
        rep[f"SLICEV{t}"] = "![" + ", ".join(str(x).replace("/", " / ") for x in v) + "]"
    s += "def sliceRowsD : List Row := [sliceRowD0, sliceRowD1, sliceRowD2]\n\n"
    s += "/-- The corners: the points `c` at the levels 65 and 65 - 65/256 with `c × f` equal to the moment of the\nmarks, not lowered (`sliceCorner0b`) and lowered by 65/256 (`sliceCorner1b`); `(w, x, y, z)` for `(x, y, z) / w`. -/\n"
    for a, mm in enumerate((m, md)):
        for b, lev in enumerate((F(65), 65 - s0)):
            c = [(x + lev*y)/data.dot(d["F"], d["F"]) for x, y in zip(data.cr(d["F"], mm), d["F"])]; w = lcm(*[x.denominator for x in c])
            assert mm == list(data.cr(c, d["F"])) and data.dot(d["F"], c) == lev and all(data.dot(q[:3], c) < q[3] for q in L[K])
            s += f"def sliceCorner{a}{b} : ℤ × ℤ × ℤ × ℤ :=\n  " + data.par((w, *[int(x*w) for x in c])) + "\n" + ("\n" if (a, b) != (1, 1) else "")
    return s, rep


# Table 3 of the paper: for each body d the group S and the direction v of a translation of S without d.
MOVES8 = [([1], (-1, 2, -2)), ([2], (1, 1, -1)), ([1, 3, 4, 5, 6], (-1, 1, 1)), ([0], (-1, -1, -1)),
          ([1], (1, 1, 0)), ([4], (-1, -1, 1)), ([3, 4, 5], (-2, -1, 2)), ([3], (1, -2, 2))]


def null1(rows):
    """the vector spanning the null space of the columns `rows` (vectors of length 3), if it has dimension 1"""
    m = len(rows); M = [[F(rows[c][r]) for c in range(m)] for r in range(3)]; piv = []; r = 0
    for c in range(m):
        q = next((i for i in range(r, 3) if M[i][c] != 0), None)
        if q is None: continue
        M[r], M[q] = M[q], M[r]; x = M[r][c]; M[r] = [y/x for y in M[r]]
        for i in range(3):
            if i != r and M[i][c] != 0: x = M[i][c]; M[i] = [a - x*b for a, b in zip(M[i], M[r])]
        piv.append(c); r += 1
        if r == 3: break
    free = [c for c in range(m) if c not in piv]
    if len(free) != 1: return None
    v = [F(0)]*m; v[free[0]] = F(1)
    for i, c in enumerate(piv): v[c] = -M[i][free[0]]
    return v


def farkas(A, B):
    """integers l >= 0 on at most four half-spaces of A and B with sum l (a,b,c) = 0 and sum l h < 0, or None"""
    from itertools import combinations
    H = list(dict.fromkeys(A + B))
    for k in (2, 3, 4):
        for sub in combinations(H, k):
            v = null1([h[:3] for h in sub])
            if v is None or 0 in v: continue
            if all(x < 0 for x in v): v = [-x for x in v]
            if not all(x > 0 for x in v): continue
            L = lcm(*[x.denominator for x in v]); v = [int(x*L) for x in v]
            if sum(l*h[3] for l, h in zip(v, sub)) < 0:
                assert all(sum(l*h[t] for l, h in zip(v, sub)) == 0 for t in range(3))
                return list(zip(v, sub))
    return None


def pairs_data(fn, tag):
    """Lean lists: the half-spaces, a mark for each pair that touches, multipliers for each pair that is apart"""
    from itertools import combinations
    d = json.load(open(fn)); n = d["n"]; L = data.bodies(d); pairs = list(combinations(range(n), 2)); mark = {}
    for C in d["certificates"]:
        for k, w, *X in C: mark.setdefault(pairs[k], (w, *X))
    s = f"/-- The half-spaces `(a, b, c, h)`, for `a x + b y + c z ≤ h`, of the {n} bodies. -/\ndef planes{tag} : List (List HS) :=\n  [" + \
        ",\n   ".join("[" + ", ".join(data.tup(h) for h in H) + "]" for H in L) + "]\n\n"
    T = []; A = []
    for i, j in pairs:
        if (i, j) in mark:
            w, *X = mark[i, j]; h = L[i][j-1]; g = L[j][i]
            assert w > 0 and g == tuple(-x for x in h) and data.dot(h[:3], X) == h[3]*w
            assert all(data.dot(q[:3], X) < q[3]*w for q in L[i] if q != h) and all(data.dot(q[:3], X) < q[3]*w for q in L[j] if q != g)
            T.append((i, j, j-1, w, *X))
        else:
            m = farkas(L[i], L[j]); assert m is not None, (i, j)
            A.append(f"({i}, {j}, [" + ", ".join(f"({l}, {data.tup(h)})" for l, h in m) + "])")
    s += f"/-- A mark `(x, y, z) / w` on the common plane of each pair `i < j` that touches: rows `(i, j, k, w, x, y, z)`. -/\ndef touch{tag} : List Row :=\n  [" + \
         ",\n   ".join(data.tup(r) for r in T) + "]\n\n"
    s += f"/-- For each other pair `i < j`: multipliers `l ≥ 0` on half-spaces of the two bodies with `∑ l (a, b, c) = 0`\nand `∑ l h < 0`. -/\ndef apart{tag} : List (ℕ × ℕ × List (ℤ × HS)) :=\n  [" + \
         ",\n   ".join(A) + "]\n"
    return s, L, len(T), len(A)


def moves_data(L):
    for d, (S, v) in enumerate(MOVES8):
        rest = [b for b in range(8) if b != d and b not in S]
        assert S and rest and d not in S and any(v) and all(data.dot(L[a][b - (b > a)][:3], v) <= 0 for a in S for b in rest)
    return ("\n/-- Table 3: for each body `d` a group `S` of other bodies and a direction `v`. -/\n"
            "def moves8 : List (List ℕ × ℤ × ℤ × ℤ) :=\n  [" + ",\n   ".join(
                "([" + ", ".join(map(str, S)) + "], " + ", ".join(map(str, v)) + ")" for S, v in MOVES8) + "]\n")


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
          base + [part(x) for x in ("five", "five2", "five3", "five4", "sep", "five5")], ["no_five_setting", "no_five_balanced_sets", "no_five_balanced", "no_five_lock"])
    write("Isolates", "# A certificate isolates a group\n\nFirst order: a split with a certificate has no first-order motion. Finite: near the identity no rigid\n"
          "placement of the group except the identity keeps the interiors disjoint, and no continuous rigid motion starts.",
          base + [part("isolates")], ["certificate_isolates_first_order", "certificate_isolates", "no_continuous_motion"])
    write("FourPairs", "# Four touching pairs across every split\n\nA certificate uses at least four pairs of bodies. So in a lock at least four pairs of touching bodies cross\n"
          "every split, a lock has at least five bodies, and a lock of n bodies has at least 2 n pairs of touching bodies.",
          base + [part("sep"), part("four")], ["four_pairs_cross", "lock_four_pairs", "lock_four_neighbours", "lock_card_ge_five", "lock_two_n_pairs"])
    if not ONLY or "Touching" in ONLY:
        s8, L8, a, b = pairs_data(p8(), "8"); assert (a, b) == (20, 8)
        s9, _, a, b = pairs_data(os.path.join(W, "nine_bodies.json"), "9"); assert (a, b) == (24, 12)
        write("Touching", "# Which bodies touch, and the removal of a body\n\nThe eight bodies: 20 pairs share a disc, the other 8 pairs have no common point, and without any one\n"
              "body some group of the other seven can be translated to infinity. The nine bodies: 24 pairs share a\ndisc, the other 12 pairs have no common point. " + conv,
              base + [part("bridge"), part("pairs"), "/-! ## The data -/\n", s8 + moves_data(L8), s9, part("pairsthm")],
              ["eight_touch_count", "eight_touch", "eight_apart", "eight_minus_one", "nine_touch_count", "nine_touch", "nine_apart"])
    write("Slices", "# Slices\n\nFrom a lock with a suitable cut body, locks with any number of further bodies.", base + [part("slices")], ["slices_depth", "slices_corners", "slices"])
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
              ["slices", "lock8", "lock9_cut", "lock_nine_depth", "lock_nine_slabs", "lock_nine_add", "lock_every_n"])


main()
