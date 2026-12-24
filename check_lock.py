#!/usr/bin/env python3
"""Checks that a configuration of convex polytopes is a lock: every split into two groups has a certificate (Definition 1.1).
Integers and fractions only, standard library only.

Usage: python check_lock.py FILE

FILE (JSON): "n", the number of bodies; "planes", one [a,b,c,h] (integers) for each pair i<j in lexicographic order, with
body i on the side a x1 + b x2 + c x3 <= h and body j on the side >= h; "cuts" (optional), further half-spaces
[body,a,b,c,h], the body also satisfies a x1 + b x2 + c x3 <= h; "certificates", for m = 1, ..., 2^(n-1)-1 the certificate of
the split in which S is the set of the bodies whose bit in m is 1 (body n-1 is never in S): a list of [k,w,X,Y,Z], integers,
w > 0, the contact on plane number k with weight w and mark (X,Y,Z)/w. Each body is the intersection of its half-spaces.
Other entries of FILE are not read.

Checked: every body is bounded and has interior points (the interiors are disjoint, because each pair has its plane); for
every split each contact crosses the split, its mark lies on its plane and strictly inside all other half-spaces of both
bodies, so it is the centre of a disc of the plane in both (a second copy of the half-space of the contact is passed over,
since it changes nothing); the forces and the moments balance and the normals span R^3.
The last line is VERIFIED, or REJECTED with the first failure (exit status 1)."""
import json, sys
from itertools import combinations
from fractions import Fraction as F


def dot(u, v): return u[0]*v[0] + u[1]*v[1] + u[2]*v[2]
def cross(u, v): return (u[1]*v[2]-u[2]*v[1], u[2]*v[0]-u[0]*v[2], u[0]*v[1]-u[1]*v[0])
def det(a, b, c): return dot(a, cross(b, c))


def spans(vs):
    a = next((v for v in vs if any(v)), None)
    if a is None: return False
    b = next((v for v in vs if any(cross(a, v))), None)
    if b is None: return False
    return any(det(a, b, v) for v in vs)


def need(ok, msg):
    if not ok:
        print("REJECTED:", msg); sys.exit(1)


def same(p, q):
    """two half-spaces (normal, offset), integers, are the same set"""
    a, b = p[0] + (p[1],), q[0] + (q[1],)
    return dot(p[0], q[0]) > 0 and all(a[i]*b[j] == a[j]*b[i] for i in range(4) for j in range(i))


def bounded(normals):
    """no direction d != 0 with N.d <= 0 for all normals N; a cone that is not 0 has an extreme ray of the form +-(N x N')"""
    if not spans(normals): return False
    for a, b in combinations(normals, 2):
        d = cross(a, b)
        if any(d) and any(all(s*dot(N, d) <= 0 for N in normals) for s in (1, -1)): return False
    return True


def check(d):
    n = d["n"]
    need(type(n) is int and 2 <= n <= 20, "n")
    pairs = list(combinations(range(n), 2)); pl = d["planes"]
    need(len(pl) == len(pairs) and all(len(p) == 4 and all(type(t) is int for t in p) and any(p[:3]) for p in pl), "planes")
    # half-spaces of each body as (plane index, outward normal, offset)
    H = [[] for _ in range(n)]
    for k, (i, j) in enumerate(pairs):
        a, b, c, h = pl[k]
        H[i].append((k, (a, b, c), h)); H[j].append((k, (-a, -b, -c), -h))
    for c in d.get("cuts", []):
        need(len(c) == 5 and all(type(t) is int for t in c) and 0 <= c[0] < n and any(c[1:4]), "cut")
        H[c[0]].append((-1, tuple(c[1:4]), c[4]))
    cert = d["certificates"]; need(len(cert) == 2**(n-1) - 1, "number of certificates")
    used = set(); lens = []
    for m in range(1, 2**(n-1)):
        rows = cert[m-1]; f = [0]*3; t = [0]*3; ns = []; seen = set()
        for r in rows:
            need(len(r) == 5 and all(type(x) is int for x in r), f"split {m}: row format")
            k, w, X = r[0], r[1], tuple(r[2:])
            need(0 <= k < len(pairs) and k not in seen and w > 0, f"split {m}: index or weight"); seen.add(k)
            i, j = pairs[k]; si, sj = m >> i & 1, m >> j & 1
            need(si != sj, f"split {m}: contact {i},{j} does not cross")
            nv = tuple(pl[k][:3]); need(dot(nv, X) == w*pl[k][3], f"split {m}: mark not on plane {i},{j}")
            for b in (i, j):
                own = next((nq, hq) for q, nq, hq in H[b] if q == k)
                for q, nq, hq in H[b]:
                    if q != k and not same((nq, hq), own): need(dot(nq, X) < w*hq, f"split {m}: mark on {i},{j} not inside both bodies")
            if not si: nv = tuple(-x for x in nv)
            g = cross(X, nv)
            for a in range(3): f[a] += w*nv[a]; t[a] += g[a]
            ns.append(nv); used.add((i, j))
        need(spans(ns), f"split {m}: normals do not span")
        need(not any(f), f"split {m}: forces do not balance")
        need(not any(t), f"split {m}: moments do not balance")
        lens.append(len(rows))
    nv = []
    for b in range(n):
        need(bounded([a for _, a, _ in H[b]]), f"body {b} is not bounded")
        V = set()
        for (_, a1, h1), (_, a2, h2), (_, a3, h3) in combinations(H[b], 3):
            D = det(a1, a2, a3)
            if D == 0: continue
            c1, c2, c3 = cross(a2, a3), cross(a3, a1), cross(a1, a2)
            x = tuple(F(h1*c1[i] + h2*c2[i] + h3*c3[i], D) for i in range(3))
            if all(dot(a, x) <= h for _, a, h in H[b]): V.add(x)
        V = list(V); need(len(V) >= 4 and spans([tuple(p-q for p, q in zip(v, V[0])) for v in V[1:]]), f"body {b} is flat or empty")
        nv.append(len(V))
    print("bodies", n, "; planes", len(pairs), "; largest absolute value of an entry", max(abs(x) for p in pl for x in p),
          "; additional half-spaces", len(d.get("cuts", [])))
    print("all bodies bounded, with interior points; vertices", nv)
    print("splits checked", len(lens), "; contacts per certificate", min(lens), "to", max(lens), "; pairs used", len(used))
    print("VERIFIED: every split has a certificate, the configuration is a lock")


if __name__ == "__main__":
    with open(sys.argv[1]) as fh: data = json.load(fh)
    check(data)
