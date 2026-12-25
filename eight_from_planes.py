"""Decides the 127 splits of the eight bodies in exact arithmetic, from the planes alone (Theorem A, second method), and checks
the stored certificates with other code than check_lock.py.

For a split let (N, q x N) run over the vertices q of the contact polygons that cross the split. An integer simplex algorithm
returns a relation with all coefficients positive (the split has a certificate) or a first-order motion; both answers are
checked. Each relation is turned into a certificate with one mark for each contact, and that is checked by the definition.

Usage: python eight_from_planes.py             the splits
       python eight_from_planes.py controls    false certificates, and planes raised by 1 one after the other"""
import collections, json, sys
import exact_simplex as L
F = L.F
DATA = 'data/eight_bodies.json'
P, n = L.load_planes(DATA)
J = json.load(open(DATA))
def rows_of(cert): return [(J['pairs'][r[0]][0], J['pairs'][r[0]][1], F(r[1]), tuple(F(x, r[1]) for x in r[2:5])) for r in cert]
SJ = [frozenset(b for b in range(n) if m >> b & 1) for m in range(1, 2**(n-1))]
def stored(P):
    H = L.halfspaces(P, n); return collections.Counter(L.check_certificate(H, n, S, rows_of(c)) or 'ok' for S, c in zip(SJ, J['certificates']))
def from_planes(C):
    """split -> (True, coefficients, labels) or (False, first-order motion, labels)"""
    res = {}
    for S in L.splits(range(n)):
        G, lab = C.gens(S)
        res[S] = L.cone_trivial(G, 6)+(lab,)
    return res

if len(sys.argv) == 1:
    C = L.Config(P, n)
    print('bodies bounded', all(C.bounded.values()), '; with interior points', all(d == 3 for d in C.dim.values()), '; vertices', [len(C.V[i]) for i in range(n)])
    print('every pair separated by its plane (vertices):', all(all(L.dot(P[p], x) <= P[p][3] for x in C.V[p[0]]) and all(L.dot(P[p], x) >= P[p][3] for x in C.V[p[1]]) for p in P))
    print('stored certificates that satisfy the definition:', stored(P)['ok'], 'of', len(J['certificates']))
    R = from_planes(C)
    print('splits', len(R), '; with a positive relation of rank 6:', sum(r[0] for r in R.values()), '; with a first-order motion:', sum(not r[0] for r in R.values()))
    nc = [len({x[:2] for x in r[2]}) for r in R.values()]
    print('contact polygons that cross a split: from', min(nc), 'to', max(nc))
    bad = 0
    for S, (good, y, lab) in R.items():
        acc = {}
        for w, (a, b, q) in zip(y, lab):
            z = acc.setdefault((a, b), [F(0), [F(0)]*3]); z[0] += w; z[1] = [s+w*t for s, t in zip(z[1], q)]
        rows = [(a, b, w, tuple(t/w for t in m)) for (a, b), (w, m) in acc.items()] if good else []
        bad += L.check_certificate(C.H, n, S, rows) != ''
    print('certificates built from the relations that satisfy the definition:', len(R)-bad, 'of', len(R))
else:
    H = L.halfspaces(P, n); S0, c0 = SJ[0], rows_of(J['certificates'][0]); r = c0[0]
    one = lambda S, rows: L.check_certificate(H, n, S, rows) or 'ACCEPTED'
    d = L.cross(H[r[0]][r[1]][:3], (1, 0, 0)); move = lambda t: [(r[0], r[1], r[2], tuple(a+b*t for a, b in zip(r[3], d)))]+c0[1:]
    print('certificate of the split {0} as stored:', one(S0, c0))
    for name, S, rows in (('weight doubled', S0, [(r[0], r[1], 2*r[2], r[3])]+c0[1:]), ('weight negative', S0, [(r[0], r[1], -r[2], r[3])]+c0[1:]),
                          ('contact left out', S0, c0[1:]), ('used for the split {1}', SJ[1], c0), ('mark moved in its plane by 1/1000000', S0, move(F(1, 10**6))),
                          ('mark moved far in its plane', S0, move(1)), ('mark moved off its plane', S0, [(r[0], r[1], r[2], (r[3][0]+1,)+r[3][1:])]+c0[1:])):
        res = one(S, rows); print('  ', name, '->', res if res == 'ACCEPTED' else 'REJECTED: '+res)
    lost = 0
    for p in sorted(P):
        Q = dict(P); Q[p] = P[p][:3]+(P[p][3]+1,)
        a, b = stored(Q)['ok'], sum(x[0] for x in from_planes(L.Config(Q, n)).values()); lost += b < 127
        print('plane %d%d raised by 1: stored certificates still valid %d, splits with a positive relation %d of 127' % (p+(a, b)))
    print('planes whose raising by 1 destroys the lock:', lost, 'of', len(P))
