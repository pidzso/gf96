"""Data of the nine bodies, computed from the planes (Proposition 4.3 and the diameters after it). The certificates are checked by
check_lock.py. Decisions are exact (fractions); floating point is used for the decimal numbers printed and to propose, for the
configurations with one body left out, a motion that is then rounded to fractions and checked exactly.

Isometries: an isometry of the configuration maps the vertices of body 0 to those of some body and keeps distances. All such
bijections are listed, each is extended to an affine map, and the map is tested on the vertex sets of all bodies.

Usage: python nine_data.py              the nine bodies
       python nine_data.py raise I J    control: the plane between the bodies I < J raised by 1"""
import sys, json
from itertools import combinations
import numpy as np
from scipy.optimize import linprog
import geometry as G, splits_from_planes as D
from fractions import Fraction as Q
d = json.load(open('data/nine_bodies.json')); d.pop('certificates')
if sys.argv[1:2] == ['raise']:
    d['planes'][list(combinations(range(9), 2)).index((int(sys.argv[2]), int(sys.argv[3])))][3] += 1
C = G.Conf(d); n = C.n
V = [C.verts(i) for i in range(n)]; P = [C.patch(k) for k in range(len(C.pairs))]
d2 = lambda a, b: G.dot(G.sub(a, b), G.sub(a, b))
print('bodies bounded', all(C.bounded(i) for i in range(n)), '; vertices', [len(v) for v in V])

def isos(A, B):
    """distance preserving bijections A -> B, as index lists"""
    if len(A) != len(B): return []
    DA = [[d2(a, b) for b in A] for a in A]; DB = [[d2(a, b) for b in B] for a in B]; res = []
    def rec(m):
        t = len(m)
        if t == len(A): res.append(list(m)); return
        for x in range(len(B)):
            if x not in m and all(DB[x][m[s]] == DA[t][s] for s in range(t)): rec(m+[x])
    rec([]); return res
def aff(A, B):
    """the affine map x -> M x + s with A[k] -> B[k]"""
    base = next(c for c in combinations(range(len(A)), 4) if G.rank([G.sub(A[i], A[c[0]]) for i in c[1:]]) == 3)
    a0 = A[base[0]]; b0 = B[base[0]]; E = [G.sub(A[i], a0) for i in base[1:]]; F = [G.sub(B[i], b0) for i in base[1:]]
    M = [G.solve3([(E[k], F[k][r]) for k in range(3)]) for r in range(3)]
    return M, tuple(b0[r]-G.dot(M[r], a0) for r in range(3))
tot = 0
for j in range(n):
    for m in isos(V[0], V[j]):
        M, s = aff(V[0], [V[j][x] for x in m]); f = lambda v: tuple(G.dot(M[r], v)+s[r] for r in range(3))
        perm = [next((q for q in range(n) if sorted(map(f, V[i])) == V[q]), None) for i in range(n)]
        if None not in perm: tot += 1; print('isometry, matrix', [[str(x) for x in r] for r in M], 'shift', [str(x) for x in s], 'bodies 0..8 ->', perm)
print('isometries of the configuration:', tot)

touch = [k for k in range(len(P)) if P[k]]
print('pairs that touch', len(touch), '; in a polygon with interior points', sum(len(P[k]) > 2 for k in touch), '; pairs that do not touch', len(P)-len(touch), ['%d%d' % C.pairs[k] for k in range(len(P)) if not P[k]])
for i in range(n):
    m = max(d2(a, b) for a, b in combinations(V[i], 2)); print('body', i, 'diameter %.5f' % float(m)**.5, '(square', str(m)+')')

need = 0
for x in range(n):
    oth = [i for i in range(n) if i != x]; best = None
    PP = [[] if x in C.pairs[k] else p for k, p in enumerate(P)]
    for m in range(1, 2**(n-2)):
        S = {oth[i] for i in range(n-1) if m >> i & 1}; g = D.gens(C, PP, S)
        A = np.array([[float(z) for z in r] for r in g]); A /= np.linalg.norm(A, axis=1)[:, None]
        r = linprog([0]*6+[-1], A_ub=np.c_[A, np.ones(len(A))], b_ub=np.zeros(len(A)), bounds=[(-1, 1)]*6+[(None, None)], method='highs')
        if r.x[6] > 1e-7 and (best is None or r.x[6] > best[0]):
            for den in (100, 1000, 10**5, 10**8):
                t = [Q(float(z)).limit_denominator(den) for z in r.x[:6]]
                if any(t) and all(sum(a*b for a, b in zip(t, q)) < 0 for q in g): best = (r.x[6], S, t); break
    need += best is not None
    print('without body', x, ': first-order motion', None if best is None else '(v;u) = (%s, %s, %s; %s, %s, %s)' % tuple(map(str, best[2]))+' of the group '+str(sorted(best[1])))
print('bodies without which the other eight form no lock:', need, 'of', n)
