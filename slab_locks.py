"""Builds the locks of 9+m bodies of Proposition 4.4(ii) explicitly for given m and checks all their splits twice.

The configuration is written with integers in the format of check_lock.py: one plane for each pair and two additional
half-spaces (the cut of K1 and the lower face of the last slab). Its certificates are those of the proofs: Lemma 4.1 with
the certificates of data/nine_bodies_cut.json and, for the slabs, the marks and weights in the proof of Theorem 4.2.
First method: check_lock.py on this configuration. Second method: splits_from_planes.py, which does not read certificates.

Usage: python slab_locks.py M [M ...]      m = M
       python slab_locks.py deep M         control: slabs 16 times as deep; the check must reject them"""
import json, math, sys
from fractions import Fraction as Q
from itertools import combinations
import check_lock, geometry as G, splits_from_planes as D
b = json.load(open('data/nine_bodies_cut.json')); e = json.load(open('data/slices.json'))
K, f, lam, nb = e['K'], tuple(e['F']), Q(e['h']), e['neighbours']; vec = lambda t: tuple(Q(x) for x in t)
W = {i: Q(e['weights'][str(i)]) for i in nb}; Qm = {i: vec(e['marks'][str(i)]) for i in nb}
pairs9 = list(combinations(range(9), 2)); pl9 = dict(zip(pairs9, b['planes']))
side = lambda i, j: pl9[i, j] if i < j else [-x for x in pl9[j, i]]        # plane with body i on the side <=
nin = {i: tuple(-x for x in side(K, i)[:3]) for i in nb}                   # normals into K
v = {}
for i in nb:   # v_i in the span of f and n_i with v_i.n_i = 0, f.v_i = 1
    u = tuple(f[t]-Q(G.dot(f, nin[i]), G.dot(nin[i], nin[i]))*nin[i][t] for t in range(3)); v[i] = tuple(x/G.dot(f, u) for x in u)
marks = lambda s: {i: tuple(Qm[i][t]-s*v[i][t] for t in range(3)) for i in nb}
def p(s, l):
    M = tuple(sum(W[i]*G.cr(marks(s)[i], nin[i])[t] for i in nb) for t in range(3)); x = G.cr(f, M)
    return tuple((x[t]+l*f[t])/G.dot(f, f) for t in range(3))
def build(m, depth):
    ep = depth/m; n = 9+m; planes = {}
    whole = lambda N, h: [int(x*Q(h).denominator) for x in N]+[Q(h).numerator]    # integer multiple of N.x <= h
    neg = tuple(-x for x in f); top = lambda j: whole(neg, -(lam-(j-1)*ep))       # f.x >= lam-(j-1) ep, slab j is on the other side
    planes.update(pl9)
    for j in range(1, m+1):
        for i in range(9): planes[i, 8+j] = top(j) if i == K else side(i, K)
        for l in range(1, j): planes[8+l, 8+j] = top(j)
    pairs = list(combinations(range(n), 2)); idx = {q: k for k, q in enumerate(pairs)}
    own = {}                                                                      # certificate of slab j against the bodies before it
    for j in range(1, m+1):
        s = (j-Q(1, 2))*ep; up = K if j == 1 else 7+j; k = idx[up, 8+j]
        own[j] = [(idx[i, 8+j], W[i], marks(s)[i]) for i in nb]+[(k, Q(1)*f[0]/abs(planes[up, 8+j][0]), p(s, lam-(j-1)*ep))]
    def integers(rows):
        L = math.lcm(*(x.denominator for _, w, q in rows for x in (w, *(w*t for t in q))))
        return [[k, int(w*L)]+[int(w*t*L) for t in q] for k, w, q in rows]
    certs = []
    for z in range(1, 2**(n-1)):
        A = {i for i in range(n) if z >> i & 1}; B = set(range(n))-A; last = n-1
        while last >= 9 and A-{last} and B-{last}: A -= {last}; B -= {last}; last -= 1
        if last >= 9: certs.append(integers(own[last-8])); continue
        if 8 in A: A = B
        certs.append([[idx[pairs9[r[0]]]]+r[1:] for r in b['certificates'][sum(1 << i for i in A)-1]])
    return {'n': n, 'planes': [planes[q] for q in pairs], 'cuts': b['cuts']+[[8+m]+whole(neg, -(lam-m*ep))], 'certificates': certs}
a = sys.argv[1:]; deep = a[0] == 'deep'
for m in map(int, a[1:] if deep else a):
    c = build(m, Q(e['s0'])*(16 if deep else 1)); print('m =', m, ': configuration of', 9+m, 'bodies, first method', flush=True)
    check_lock.check(c)
    ok, bad = D.decide(G.Conf({k: c[k] for k in ('n', 'planes', 'cuts')}))
    print('second method: splits with an exact positive relation of rank 6:', ok, 'of', 2**(8+m)-1, '; splits without one:', len(bad), flush=True)
