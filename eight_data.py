"""Data of the eight bodies, computed from the planes (Proposition 3.2, Table 3, and the last sentence on the second method in
Section 8). The decisions are exact (integers and fractions); square roots are taken only for the decimal numbers printed.
Usage: python eight_data.py"""
import itertools, math
import exact_simplex as L
F = L.F
P, n = L.load_planes('data/eight_bodies.json'); C = L.Config(P, n)
d2 = lambda a, b: L.dot(L.sub(a, b), L.sub(a, b))
diam2 = lambda V: max((d2(a, b) for a, b in itertools.combinations(V, 2)), default=F(0))
def lam(V, N):
    """polygon V in convex order: area vector = lam*N, lam > 0"""
    s = [F(0)]*3
    for a, b in zip(V[1:], V[2:]): s = [x+y for x, y in zip(s, L.cross(L.sub(a, V[0]), L.sub(b, V[0])))]
    k = next(t for t in range(3) if N[t]); l = s[k]/N[k]/2
    assert all(s[t] == 2*l*N[t] for t in range(3)); return abs(l)
norm = lambda N: math.sqrt(L.dot(N, N))
def body(C, i):
    """volume, centroid, facets (neighbour, sides) and facet areas of body i"""
    area = {}
    V = C.V[i]; fac = []; vol = F(0); c0 = tuple(sum(p[t] for p in V)/len(V) for t in range(3)); M = [F(0)]*3
    for j, h in C.H[i].items():
        X = [p for p in V if L.dot(h, p) == h[3]]
        if L.affdim(X) == 2:
            X = L.order(X, h[:3]); area[i, j] = lam(X, h[:3]); fac.append((j, len(X)))
            for a, b in zip(X[1:], X[2:]):
                v = abs(L.det3(L.sub(X[0], c0), L.sub(a, c0), L.sub(b, c0)))/6; vol += v
                for t in range(3): M[t] += v*(X[0][t]+a[t]+b[t]+c0[t])/4
    return vol, tuple(m/vol for m in M), fac, area
vols, cents, area = [], [], {}
for i in range(n):
    V = C.V[i]; vol, cen, fac, ar = body(C, i); vols.append(vol); cents.append(cen); area.update(ar); E = sum(k for _, k in fac)//2
    print('body', i, ' V', len(V), 'E', E, 'F', len(fac), ' Euler', len(V)-E+len(fac), ' facets (plane shared with body: sides)', fac, ' planes that are no facet', [j for j in C.H[i] if j not in dict(fac)],
       ' simple' if all(sum(L.dot(h, p) == h[3] for h in C.H[i].values()) == 3 for p in V) else ' NOT simple', ' diam %.6f' % math.sqrt(diam2(V)), 'vol %.6g' % vol)
allv = [p for i in range(n) for p in C.V[i]]
print('all vertices: max |coordinate| %.6f' % max(abs(x) for p in allv for x in p), ' diameter of the union %.6f' % math.sqrt(diam2(allv)), ' max denominator', max(x.denominator for p in allv for x in p), ' distinct vertices', len(set(allv)), 'of', len(allv))
names = {2: 'polygon', 1: 'segment', 0: 'point', -1: 'none'}
for d in (2, 1, 0, -1): print('touch in', names[d], [k for k in C.kind if C.kind[k] == d])
rows = []
for k, v in C.C.items():
    if C.kind[k] == 2:
        N = P[k][:3]; l = lam(v, N); rows.append((float(diam2(v))**.5, k, len(v), float(l)*norm(N), float(l/area[k]), float(l/area[k[1], k[0]])))
rows.sort(); print('contact polygons: diameter, pair, sides, area, share of the facet of the first body, of the second body')
for r in rows: print('   %.5f %s %d %.6f %.3f %.3f' % r)
print('neighbours of each body', [sum(1 for k in C.kind if C.kind[k] == 2 and i in k) for i in range(n)])
print('SYMMETRY: volumes pairwise different (exact)', len(set(vols)) == n, ' centroids span space', L.rank([L.sub(c, cents[0]) for c in cents[1:]]) == 3)
C9 = L.Config(*L.load_planes('data/nine_bodies.json')); v9 = {body(C9, i)[0] for i in range(9)}
print(' control, the nine bodies (threefold symmetry): volumes pairwise different', len(v9) == 9, ', different volumes', len(v9))

def nice(t, ok):
    m = max(abs(x) for x in t)
    for k in range(1, 100000):
        r = [round(x/m*k) for x in t]
        if any(r) and ok(r): return r
print('WITHOUT ONE BODY')
for d in range(n):
    B = [b for b in range(n) if b != d]; mov = strict = inf = 0; tot = 0; bs = bt = None
    for S in L.splits(B):
        tot += 1
        G, _ = C.gens(S, B)
        good, y = L.cone_trivial(G, 6)
        if good: continue
        mov += 1
        # strict: all contacts of the split, segments and points included
        G0, _ = C.gens(S, B, 0)
        t = L.strict_motion(G0, 6)
        if t:
            strict += 1; r = nice(t, lambda r: all(sum(a*b for a, b in zip(r, g)) < 0 for g in G0))
            if r and (bs is None or max(map(abs, r)) < max(map(abs, bs[1]))): bs = (sorted(S), r)
        # translation to infinity: N_ab . v <= 0 for every crossing pair, touching or not
        NN = [C.H[a][b][:3] for a in S for b in B if b not in S]
        g3, v = L.cone_trivial(NN, 3)
        if not g3:
            inf += 1; r = nice(v, lambda r: all(L.dot(r, N) <= 0 for N in NN))
            if r and (bt is None or max(map(abs, r)) < max(map(abs, bt[1]))): bt = (sorted(S), r)
    print(' without body', d, ': splits', tot, ' with a first-order motion', mov, ' strictly opening', strict, ' group translates to infinity', inf, '| strictly opening motion (S,(v;u)):', bs, '| translation:', bt)
# control: the full configuration must have none of these
print(' control, all eight bodies: groups with a strictly opening motion', sum(L.strict_motion(C.gens(S, None, 0)[0], 6) is not None for S in L.splits(range(n))), '; groups that translate to infinity', sum(not L.cone_trivial([C.H[a][b][:3] for a in S for b in range(n) if b not in S], 3)[0] for S in L.splits(range(n))))
