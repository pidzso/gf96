"""Exact geometry and exact linear feasibility (fraction-free simplex with Bland's rule), integers and fractions only.
Module of eight_from_planes.py and eight_data.py; shares no code with geometry.py."""
import itertools, json
from fractions import Fraction as F
from math import gcd

def load_planes(path):
    """{(i,j): (a,b,c,h)} and the number of bodies; the certificates of the file are not used here"""
    d = json.load(open(path)); n = d['n']
    P = dict(zip(itertools.combinations(range(n), 2), map(tuple, d['planes'])))
    assert len(P) == len(d['planes'])
    return P, n

dot = lambda a, b: a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
cross = lambda a, b: (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
sub = lambda a, b: (a[0]-b[0], a[1]-b[1], a[2]-b[2])

def rank(rows):
    M = [[F(x) for x in r] for r in rows]; r = 0
    if not M: return 0
    for c in range(len(M[0])):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]
        for i in range(r+1, len(M)):
            if M[i][c] != 0:
                f = M[i][c]/M[r][c]
                M[i] = [x-f*y for x, y in zip(M[i], M[r])]
        r += 1
        if r == len(M): break
    return r

def nullvec(rows, n):
    M = [[F(x) for x in r] for r in rows]; piv = []; r = 0
    for c in range(n):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]
        d = M[r][c]; M[r] = [x/d for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c]; M[i] = [x-f*y for x, y in zip(M[i], M[r])]
        piv.append(c); r += 1
    free = [c for c in range(n) if c not in piv]
    if not free: return None
    v = [F(0)]*n; v[free[0]] = F(1)
    for i, c in enumerate(piv): v[c] = -M[i][free[0]]
    return v

def det3(a, b, c): return dot(a, cross(b, c))

def meet3(A, B, C):
    d = det3(A[:3], B[:3], C[:3])
    if d == 0: return None
    # Cramer: x = (hA B x C + hB C x A + hC A x B)/d
    u, v, w = cross(B, C), cross(C, A), cross(A, B)
    return tuple(F(A[3]*u[t]+B[3]*v[t]+C[3]*w[t], d) if all(isinstance(z,int) for z in (A[3],B[3],C[3])) else (A[3]*u[t]+B[3]*v[t]+C[3]*w[t])/d for t in range(3))

def halfspaces(P, n):
    """H[i][j] = (a,b,c,h): body i satisfies (a,b,c).x <= h, normal points from i to j"""
    H = {i: {} for i in range(n)}
    for (i, j), (a, b, c, h) in P.items():
        H[i][j] = (a, b, c, h); H[j][i] = (-a, -b, -c, -h)
    return H

def poly_vertices(hs):
    V = set()
    for A, B, C in itertools.combinations(hs, 3):
        x = meet3(A, B, C)
        if x is not None and all(dot(h, x) <= h[3] for h in hs): V.add(x)
    return sorted(V)

def affdim(pts):
    return -1 if not pts else rank([sub(p, pts[0]) for p in pts[1:]]) if len(pts) > 1 else 0

def patch(Hi, Hj, i, j):
    """vertices of B_i cap B_j, which lies in the plane of the pair"""
    pl = Hi[j]
    oth = [h for k, h in Hi.items() if k != j]+[h for k, h in Hj.items() if k != i]
    V = set()
    for A, B in itertools.combinations(oth, 2):
        x = meet3(pl, A, B)
        if x is not None and all(dot(h, x) <= h[3] for h in oth): V.add(x)
    return sorted(V)

def order(pts, N):
    """convex polygon order round the centroid, exact"""
    m = len(pts); c = tuple(sum(p[t] for p in pts)/m for t in range(3))
    e1 = sub(pts[0], c); e2 = cross(N, e1)
    def half(p):
        d = sub(p, c); x, y = dot(d, e1), dot(d, e2)
        return (0 if (y > 0 or (y == 0 and x > 0)) else 1)
    import functools
    def cmp(p, q):
        hp, hq = half(p), half(q)
        if hp != hq: return hp-hq
        s = dot(N, cross(sub(p, c), sub(q, c)))
        return -1 if s > 0 else (1 if s < 0 else 0)
    return sorted(pts, key=functools.cmp_to_key(cmp))

def intscale(v):
    """integer vector g and scale c > 0 with g = c v"""
    L = 1
    for x in v: L = L*F(x).denominator//gcd(L, F(x).denominator)
    w = [int(x*L) for x in v]; g = 0
    for x in w: g = gcd(g, x)
    g = g or 1
    return [x//g for x in w], F(L, g)

def phase1(cols, b):
    """find y >= 0 with sum y_k cols[k] = b, simplex with Bland's rule on a fraction-free integer tableau.
    returns ('feasible', y) or ('infeasible', t) with t.cols[k] <= 0 for all k and t.b > 0. Both answers re-checked."""
    m, n = len(b), len(cols)
    sc = [intscale(c) for c in cols]; bi, bs = intscale(b)
    sg = [1 if x >= 0 else -1 for x in bi]
    T = [[sg[i]*sc[k][0][i] for k in range(n)]+[int(i == j) for j in range(m)]+[sg[i]*bi[i]] for i in range(m)]
    T.append([-sum(T[i][k] for i in range(m)) for k in range(n)]+[0]*m+[-sum(T[i][-1] for i in range(m))])
    D = 1; bas = [n+i for i in range(m)]
    while True:
        z = T[m]
        e = next((k for k in range(n) if z[k] < 0), None)
        if e is None: break
        i = None
        for r in range(m):
            if T[r][e] > 0:
                if i is None: i = r; continue
                c = T[r][-1]*T[i][e]-T[i][-1]*T[r][e]
                if c < 0 or (c == 0 and bas[r] < bas[i]): i = r
        assert i is not None
        p = T[i][e]; R = T[i]
        for r in range(m+1):
            if r != i:
                f = T[r][e]; T[r] = [(x*p-f*y)//D for x, y in zip(T[r], R)]
        D = p; bas[i] = e
    z = T[m]
    if z[-1] == 0:
        y = [F(0)]*n
        for i in range(m):
            if bas[i] < n: y[bas[i]] = F(T[i][-1], D)*sc[bas[i]][1]/bs
        assert all(x >= 0 for x in y) and all(sum(y[k]*cols[k][i] for k in range(n) if y[k]) == b[i] for i in range(m))
        return 'feasible', y
    t = [sg[i]*(1-F(z[n+i], D)) for i in range(m)]; t = [F(x) for x in intscale(t)[0]]
    assert all(sum(t[i]*cols[k][i] for i in range(m)) <= 0 for k in range(n)) and sum(t[i]*b[i] for i in range(m)) > 0
    return 'infeasible', t

def cone_trivial(G, dim):
    """is {t : t.g <= 0 for all g in G} = {0}?  (True, y) with y_k >= 1, sum y_k g_k = 0, rank dim; else (False, t) t != 0 legal"""
    if rank(G) < dim:
        t = nullvec(G, dim) if G else [F(1)]+[F(0)]*(dim-1)
        assert any(t) and all(sum(a*b for a, b in zip(t, g)) == 0 for g in G)
        return False, t
    st, y = phase1(G, [-sum(g[i] for g in G) for i in range(dim)])
    if st == 'feasible':
        y = [1+a for a in y]
        assert all(a >= 1 for a in y) and all(sum(y[k]*G[k][i] for k in range(len(G))) == 0 for i in range(dim))
        return True, y
    # y = t: t.g <= 0 for all g, t.(sum g) < 0
    assert any(y) and all(sum(a*b for a, b in zip(y, g)) <= 0 for g in G)
    return False, y

def strict_motion(G, dim):
    """t with t.g < 0 for all g, or None"""
    st, t = phase1([list(g)+[1] for g in G], [0]*dim+[1])
    if st == 'feasible': return None
    # t.g + s <= 0, s > 0
    assert all(sum(a*b for a, b in zip(t[:dim], g)) < 0 for g in G)
    return t[:dim]

def wrench(N, q):
    """N.(v + u x q) = (v,u).(N, q x N)"""
    return tuple(N)+cross(q, N)

class Config:
    def __init__(s, P, n):
        s.n, s.P = n, P; s.H = halfspaces(P, n)
        s.V = {i: poly_vertices(list(s.H[i].values())) for i in range(n)}
        s.bounded = {i: cone_trivial([h[:3] for h in s.H[i].values()], 3)[0] for i in range(n)}
        s.dim = {i: affdim(s.V[i]) for i in range(n)}
        s.C = {}; s.kind = {}
        for i, j in itertools.combinations(range(n), 2):
            v = patch(s.H[i], s.H[j], i, j); d = affdim(v)
            s.kind[i, j] = d
            if d == 2: v = order(v, s.P[i, j][:3])
            s.C[i, j] = v
    def gens(s, S, bodies=None, mindim=2):
        """wrenches of the crossing contacts, N out of the body in S"""
        bodies = range(s.n) if bodies is None else bodies
        G, lab = [], []
        for i, j in itertools.combinations(bodies, 2):
            if (i in S) != (j in S) and s.kind[i, j] >= mindim:
                a, b = (i, j) if i in S else (j, i)
                N = s.H[a][b][:3]
                for q in s.C[i, j]: G.append(wrench(N, q)); lab.append((a, b, q))
        return G, lab

def splits(bodies):
    """each split once: S is the side without the last body"""
    bodies = list(bodies)
    for m in range(1, 2**(len(bodies)-1)):
        yield frozenset(b for t, b in enumerate(bodies[:-1]) if m >> t & 1)

def check_certificate(H, n, S, rows):
    """definition of a certificate, on the half-spaces only. rows: (i, j, w, p). returns '' or a reason"""
    if not S or len(S) >= n: return 'not a split'
    f = [F(0)]*6; Ns = []
    for i, j, w, p in rows:
        if (i in S) == (j in S): return 'not crossing'
        a, b = (i, j) if i in S else (j, i)
        if not w > 0: return 'weight'
        if dot(H[a][b], p) != H[a][b][3]: return 'mark off plane'
        for x, y in ((a, b), (b, a)):
            for k, h in H[x].items():
                if k != y and not dot(h, p) < h[3]: return 'mark not inside'
        N = H[a][b][:3]; Ns.append(N)
        for t, g in enumerate(wrench(N, p)): f[t] += w*g
    if any(f[:3]): return 'force'
    if any(f[3:]): return 'moment'
    if rank(Ns) < 3: return 'rank'
    return ''
