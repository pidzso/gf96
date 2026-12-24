#!/usr/bin/env python3
"""Checks the hypotheses of Theorem 4.2 for the data of Proposition 4.4(ii), for every number m of slabs at once.
Integers and fractions only, standard library only.

Usage: python check_slices.py data/nine_bodies_cut.json data/slices.json     (run check_lock.py on the first file as well)

K is the body that is cut, K1 = K cut to f.x >= h (h is lambda in the paper). Checked:
 1 the first file cuts exactly K, by f.x >= h;
 2 f = sum w_i n_i with w_i > 0, n_i the normal into K of the plane between K and neighbour i, and the n_i are independent;
 3 the marks Q_i lie on the plane between K and neighbour i, and f.Q_i = h; v_i is parallel to that plane and f.v_i = 1;
 4 for s in {0,s0}: f.M(s) = 0, M(s) = sum w_i (Q_i - s v_i) x n_i, and the points Q_i - s v_i lie strictly inside every other
   half-space of K (uncut) and of neighbour i;
 5 for s in {0,s0} and l in {h-s0,h}: the point p(s,l) with p x f = M(s), f.p = l lies strictly inside K (uncut).
Everything in 4 and 5 is affine in (s,l), so it holds on the whole square. s = 0, l = h is hypothesis (3) of the theorem.
The last line is VERIFIED, or REJECTED with the first failure (exit status 1)."""
import json, sys
from fractions import Fraction as F
from itertools import combinations
dot = lambda a, b: sum(x*y for x, y in zip(a, b))
cr = lambda u, v: (u[1]*v[2]-u[2]*v[1], u[2]*v[0]-u[0]*v[2], u[0]*v[1]-u[1]*v[0])
add = lambda a, b, t=1: tuple(x+t*y for x, y in zip(a, b))
def need(c, m):
    if not c: print("REJECTED:", m); sys.exit(1)
b = json.load(open(sys.argv[1])); f = json.load(open(sys.argv[2])); n = b["n"]; K = f["K"]; FF = tuple(f["F"]); h = f["h"]
need(b["cuts"] == [[K, -FF[0], -FF[1], -FF[2], -h]], "cut of the base")
H = [{} for _ in range(n)]
for (i, j), p in zip(combinations(range(n), 2), b["planes"]): H[i][j] = (tuple(p[:3]), p[3]); H[j][i] = (tuple(-x for x in p[:3]), -p[3])
nb = f["neighbours"]; vec = lambda t: tuple(F(x) for x in t); txt = lambda t: "(" + ", ".join(map(str, t)) + ")"
w = {q: F(f["weights"][str(q)]) for q in nb}; Q = {q: vec(f["marks"][str(q)]) for q in nb}; v = {q: vec(f["shift"][str(q)]) for q in nb}
inn = {q: tuple(-x for x in H[K][q][0]) for q in nb}; s0 = F(f["s0"]); need(s0 > 0 and all(x > 0 for x in w.values()), "sign")
print("f =", txt(FF), " lambda =", h, " s0 =", s0)
for q in nb: print("neighbour", q, ": n =", txt(inn[q]), " w =", w[q], " Q =", txt(Q[q]))
S = (F(0),)*3
for q in nb: S = add(S, inn[q], w[q])
need(S == vec(FF), "f is not the sum of the forces")
need(len(nb) == 3 and dot(inn[nb[0]], cr(inn[nb[1]], inn[nb[2]])) != 0, "normals")
for q in nb: need(dot(H[K][q][0], Q[q]) == H[K][q][1] and dot(FF, Q[q]) == h and dot(H[K][q][0], v[q]) == 0 and dot(FF, v[q]) == 1, "mark or shift")
def mom(s):
    M = (F(0),)*3
    for q in nb: M = add(M, cr(add(Q[q], v[q], -s), inn[q]), w[q])
    return M
corners = 0
for s in (F(0), s0):
    M = mom(s); need(dot(M, FF) == 0, "moment along f")
    for q in nb:
        x = add(Q[q], v[q], -s)
        need(all(dot(N, x) < k for z, (N, k) in H[K].items() if z != q), "mark not inside K"); need(all(dot(N, x) < k for z, (N, k) in H[q].items() if z != K), "mark not inside the neighbour")
    G = dot(FF, FF)
    for lev in (F(h), h-s0):
        p = add(tuple(x/G for x in cr(FF, M)), FF, lev/G); need(cr(p, FF) == M and dot(FF, p) == lev, "point p"); need(all(dot(N, p) < k for N, k in H[K].values()), "point p not inside K")
        corners += 1
print("corners of the square checked", corners)
print("VERIFIED: the hypotheses hold for m slabs of depth s0/m, for every m; body", K, "neighbours", nb)
