"""Reads a lock (planes and certificates), re-derives everything with its own exact arithmetic, and writes Lean data.

Bodies: list i holds, for j != i in increasing order, the half-space of body i given by the plane of the
pair (outward normal and offset), then the extra cuts. Everything a certificate needs is recomputed here
from the planes: the marks must lie on the plane and strictly inside all other half-spaces, forces and
moments must balance, normals must span."""
import json, sys
from fractions import Fraction as F
from itertools import combinations


def dot(a, b): return sum(x*y for x, y in zip(a, b))
def cr(u, v): return (u[1]*v[2]-u[2]*v[1], u[2]*v[0]-u[0]*v[2], u[0]*v[1]-u[1]*v[0])


def bodies(d):
    n = d["n"]; P = [[None]*n for _ in range(n)]
    for (i, j), p in zip(combinations(range(n), 2), d["planes"]):
        P[i][j] = tuple(p); P[j][i] = tuple(-x for x in p)
    L = [[P[i][j] for j in range(n) if j != i] for i in range(n)]
    for c in d.get("cuts", []): L[c[0]].append(tuple(c[1:]))
    return L


def vertices(H):
    V = set()
    for a, b, c in combinations(H, 3):
        D = dot(a[:3], cr(b[:3], c[:3]))
        if D == 0: continue
        x = [F(a[3]*p + b[3]*q + c[3]*r, D) for p, q, r in
             zip(cr(b[:3], c[:3]), cr(c[:3], a[:3]), cr(a[:3], b[:3]))]
        if all(dot(h[:3], x) <= h[3] for h in H): V.add(tuple(x))
    return sorted(V)


def inner(H):
    """a rational point strictly inside, with a small denominator"""
    V = vertices(H); c = [sum(v[i] for v in V)/len(V) for i in range(3)]
    w = 1
    while True:
        x = [round(t*w) for t in c]
        if all(dot(h[:3], x) < h[3]*w for h in H): return (w, *x)
        w += 1


def rows(d, L):
    n = d["n"]; pairs = list(combinations(range(n), 2)); out = []
    assert len(d["certificates"]) == 2**(n-1) - 1
    for m, C in enumerate(d["certificates"], 1):
        R = []
        for k, w, *X in C:
            i, j = pairs[k]
            if not m >> i & 1: i, j = j, i
            assert m >> i & 1 and not m >> j & 1 and w > 0
            q = j - (j > i); h = L[i][q]; g = L[j][i - (i > j)]
            assert g == tuple(-x for x in h) and dot(h[:3], X) == h[3]*w
            assert all(dot(s[:3], X) < s[3]*w for s in L[i] if s != h)
            assert all(dot(s[:3], X) < s[3]*w for s in L[j] if s != g)
            R.append((i, j, q, w, *X))
        N = [L[r[0]][r[2]][:3] for r in R]
        assert all(sum(r[3]*v[t] for r, v in zip(R, N)) == 0 for t in range(3))
        assert all(sum(cr(r[4:], v)[t] for r, v in zip(R, N)) == 0 for t in range(3))
        assert any(dot(a, cr(b, c)) for a, b, c in combinations(N, 3))
        out.append(R)
    return out


def tup(t): return "⟨" + ", ".join(str(x) for x in t) + "⟩"
def par(t): return "(" + ", ".join(str(x) for x in t) + ")"


def lean_data(fn, tag, what):
    d = json.load(open(fn)); L = bodies(d); R = rows(d, L)
    s = [f"/-- {what} -/", f"def planes{tag} : List (List HS) :="]
    s.append("  [" + ",\n   ".join("[" + ", ".join(tup(h) for h in H) + "]" for H in L) + "]\n")
    s += ["/-- An interior point of each body: `(w, x, y, z)` for `(x, y, z) / w`. -/",
          f"def inner{tag} : List (ℤ × ℤ × ℤ × ℤ) :=", "  [" + ", ".join(par(inner(H)) for H in L) + "]\n"]
    for m, C in enumerate(R, 1):
        s.append(f"def cert{tag}_{m} : List Row :=\n  [" + ",\n   ".join(tup(r) for r in C) + "]")
    names = [f"cert{tag}_{m}" for m in range(1, len(R)+1)]; B = [names[i:i+32] for i in range(0, len(names), 32)]
    for k, b in enumerate(B):
        s.append(f"\n/-- The certificates of the masks {32*k+1} to {32*k+len(b)}. -/\ndef block{tag}_{k} : List (List Row) :=")
        s.append("  [" + ",\n   ".join(", ".join(b[i:i+8]) for i in range(0, len(b), 8)) + "]")
        s.append(f"\ntheorem check{tag}_{k} : splitsCheck planes{tag} {d['n']} {32*k+1} block{tag}_{k} = true := by decide +kernel")
    s.append(f"\n/-- The certificates of the masks 1, ..., {len(R)}. -/\ndef certs{tag} : List (List Row) :=")
    s.append("  " + " ++ (".join(f"block{tag}_{k}" for k in range(len(B))) + ")"*(len(B)-1))
    t = f"check{tag}_{len(B)-1}"
    for k in range(len(B)-2, -1, -1): t = f"splitsCheck_append ({t}) _ _ check{tag}_{k} rfl"
    s.append(f"\ntheorem splits{tag} : splitsCheck planes{tag} {d['n']} 1 certs{tag} = true :=\n  {t}\n")
    return "\n".join(s), L


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf8")
    print(lean_data(sys.argv[1], sys.argv[2], sys.argv[3])[0])
