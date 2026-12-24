"""Compares the numbers printed in gf96.tex with the data files and with values recomputed from them: Tables 1 to 5, the data
of Propositions 4.4 and 4.5, and the decimal numbers in Proposition 3.2 and after Proposition 4.3. The comparisons and the
geometry are exact; square roots are taken only to round decimal numbers. The geometry code is its own.

Usage: python check_tables.py            the paper as it is
       python check_tables.py altered    controls: one number of the text is changed in memory, one after the other"""
import json, math, re, sys
from fractions import Fraction as F
from itertools import combinations
dot = lambda a, b: a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
cr = lambda u, v: (u[1]*v[2]-u[2]*v[1], u[2]*v[0]-u[0]*v[2], u[0]*v[1]-u[1]*v[0])
sub = lambda a, b: tuple(x-y for x, y in zip(a, b))
neg = lambda a: tuple(-x for x in a)
det = lambda a, b, c: dot(a, cr(b, c))
ints = lambda s: tuple(map(int, re.findall(r'-?\d+', s)))
load = lambda name: json.load(open('data/'+name+'.json'))

def table(tex, label):
    i = tex.index('\\label{tab:%s}' % label); return tex[tex.rindex('\\begin{tabular}', 0, i):i]
def plane_rows(t):
    """pair -> (normal, offset, asterisk)"""
    return {(int(m.group(1)), int(m.group(2))): (ints(m.group(4)), int(m.group(5)), bool(m.group(3)))
            for m in re.finditer(r'\$(\d)(\d)(\^\*)?\$\s*&\s*\$([^$]*?)\\mid([^$]*?)\$', t)}
def halfspaces(n, planes):
    """H[i][j] = (normal out of body i, offset) of the plane between bodies i and j"""
    H = [{} for _ in range(n)]
    for (i, j), (N, h) in planes.items(): H[i][j] = (tuple(N), h); H[j][i] = (neg(N), -h)
    return H
def from_file(d): return {p: (tuple(q[:3]), q[3]) for p, q in zip(combinations(range(d['n']), 2), d['planes'])}
def verts(hs):
    V = {}
    for a, b, c in combinations(list(hs), 3):
        D = det(a[0], b[0], c[0])
        if D == 0: continue
        c1, c2, c3 = cr(b[0], c[0]), cr(c[0], a[0]), cr(a[0], b[0])
        x = tuple(F(a[1]*c1[i]+b[1]*c2[i]+c[1]*c3[i], D) for i in range(3))
        if all(dot(N, x) <= h for N, h in hs): V[x] = 1
    return list(V)
def bounded(hs):
    for a, b in combinations([N for N, _ in hs], 2):
        d = cr(a, b)
        if any(d) and any(all(dot(N, e) <= 0 for N, _ in hs) for e in (d, neg(d))): return False
    return any(det(a[0], b[0], c[0]) for a, b, c in combinations(hs, 3))
def contact(H, i, j): return verts(list(H[i].values())+list(H[j].values()))
def touching(H): return {(i, j): P for i, j in combinations(range(len(H)), 2) for P in [contact(H, i, j)] if P}
def diam(P): return math.sqrt(float(max(dot(sub(a, b), sub(a, b)) for a, b in combinations(P, 2))))
def area(P, N):
    c = tuple(sum(p[i] for p in P)/len(P) for i in range(3)); e1 = sub(P[0], c); e2 = cr(N, e1); l = lambda v: math.sqrt(float(dot(v, v)))
    P = sorted(P, key=lambda p: math.atan2(float(dot(sub(p, c), e2))/l(e2), float(dot(sub(p, c), e1))/l(e1)))    # order round the centre
    s = (F(0),)*3
    for a, b in zip(P[1:], P[2:]): s = tuple(x+y for x, y in zip(s, cr(sub(a, P[0]), sub(b, P[0]))))
    return l(s)/2
def facets(V, hs): return sum(1 for f in {frozenset(v for v in V if dot(N, v) == h) for N, h in hs} if len(f) >= 3)
def number(tex, pattern): return re.search(pattern, tex).group(1)

def checks(tex):
    """yields (what, result)"""
    # Table 1
    R = plane_rows(table(tex, 'planes')); P8 = {p: r[:2] for p, r in R.items()}; H = halfspaces(8, P8); T = touching(H); V = [verts(list(h.values())) for h in H]
    yield 'Table 1: 28 planes, equal to those of data/eight_bodies.json', len(R) == 28 and P8 == from_file(load('eight_bodies'))
    yield 'Table 1: the pairs with an asterisk are the 8 pairs that do not touch, the other 20 touch in polygons', {p for p in R if R[p][2]} == set(R)-set(T) and len(T) == 20 and all(len(P) > 2 for P in T.values())
    # Table 2
    num = lambda s: tuple(F(x) for x in ints(s)); rows = []
    for m in re.finditer(r'^\$(\d)\$ & \$(\d+)\$ & \$\(([-\d,]+)\)\$ & \$\\frac1\{(\d+)\}\(([-\d,]+)\)\$ & \$(?:\\frac1\{?(\d+)\}?)?\(([-\d,]+)\)\$', table(tex, 'cert'), re.M):
        rows.append((int(m[1]), int(m[2]), ints(m[3]), tuple(x/int(m[4]) for x in num(m[5])), tuple(x/int(m[6] or 1) for x in num(m[7]))))
    ok = [r[0] for r in rows] == [2, 3, 4, 6]
    for j, w, N, p, M in rows:
        ok &= H[5][j][0] == N and dot(N, p) == H[5][j][1] and tuple(w*x for x in cr(p, N)) == M
        ok &= all(dot(A, p) < h for a, b in ((5, j), (j, 5)) for q, (A, h) in H[a].items() if q != b)
    yield 'Table 2: normals, marks inside both bodies, products w p x N', ok
    yield 'Table 2: both sums are 0, any three normals are independent', all(sum(r[1]*r[2][i] for r in rows) == 0 == sum(r[4][i] for r in rows) for i in range(3)) and all(det(a[2], b[2], c[2]) for a, b, c in combinations(rows, 3))
    # Table 3
    for i in range(8):
        m = re.search(r'^\$%d\$ & \$(\d+),(\d+),(\d+)\$ & \$([\d.]+)\$ & \$([\d,]+)\$ & \$([\d,]+)\$ & \$\(([-\d,]+)\)\$' % i, table(tex, 'data').replace('2.6ex}%\n', '2.6ex}\n'), re.M)
        S = set(ints(m[6])); v = ints(m[7]); rest = set(range(8))-{i}-S; f = facets(V[i], list(H[i].values()))
        yield 'Table 3, body %d: vertices, edges, facets, diameter, neighbours' % i, ints(','.join(m.group(1, 2, 3))) == (len(V[i]), len(V[i])+f-2, f) and m[4] == '%.3f' % diam(V[i]) and set(ints(m[5])) == {j for j in range(8) if (min(i, j), max(i, j)) in T}
        yield 'Table 3, body %d: N.v <= 0 for every plane between S and the remaining bodies' % i, bool(S and rest) and any(v) and i not in S and all(dot(H[a][b][0], v) <= 0 for a in S for b in rest)
    d = min((diam(P), p) for p, P in T.items()); a = min((area(P, H[p[0]][p[1]][0]), p) for p, P in T.items())
    yield 'Proposition 3.2(iv): union diameter; smallest contact polygons 36 and 37', (number(tex, r'union has diameter \$([\d.]+)\$') == '%.3f' % diam([x for W in V for x in W])
        and number(tex, r'pair \$36\$, with diameter \$([\d.]+)\$') == '%.5f' % d[0] and d[1] == (3, 6) and number(tex, r'pair \$37\$, with area \$([\d.]+)\$') == '%.5f' % a[0] and a[1] == (3, 7))
    # Table 4
    R = plane_rows(table(tex, 'nine')); sg = (1, 2, 0, 4, 5, 3, 7, 8, 6); P9 = {}; star = set()
    for (i, j), (N, h, s) in R.items():
        for _ in range(3):
            P9[min(i, j), max(i, j)] = (N, h) if i < j else (neg(N), -h)
            if s: star.add((min(i, j), max(i, j)))
            i, j, N = sg[i], sg[j], (N[2], N[0], N[1])
    H = halfspaces(9, P9); T = touching(H)
    yield 'Table 4: 12 planes, their images under the rotation are the 36 planes of data/nine_bodies.json and of data/nine_bodies_cut.json', len(R) == 12 and P9 == from_file(load('nine_bodies')) == from_file(load('nine_bodies_cut'))
    yield 'Table 4: the images of the pairs with an asterisk are the 12 pairs that do not touch', star == set(P9)-set(T) and len(star) == 12
    m = re.search(r'\$0,1,2\$ have diameter \$([\d.]+)\$, the bodies \$3,4,5\$ have diameter \$([\d.]+)\$, and the bodies \$6,7,8\$ have diameter \$([\d.]+)\$', tex)
    yield 'diameters after Proposition 4.3', [m[1+i//3] for i in range(9)] == ['%.3f' % diam(verts(list(h.values()))) for h in H]
    # Proposition 4.4
    s = load('slices'); t = tex[tex.index('\\label{prop:slices}'):tex.index('Proof of Theorem \\ref{thm:B}')]; nb = [str(x) for x in s['neighbours']]
    q = lambda v: tuple(F(x) for x in v)
    yield 'Proposition 4.4: K, f, lambda, s_0 as in data/slices.json', 'Let $K$ be body $%d$' % s['K'] in t and ints(number(t, r'\$f=\(([-\d,]+)\)\$')) == tuple(s['F']) and int(number(t, r'\\lambda=(\d+)\$')) == s['h'] and 's_0=\\frac{65}{256}' in t and F(s['s0']) == F(65, 256)
    yield 'Proposition 4.4: normals', [ints(x) for x in re.findall(r'n_\d=\(([-\d,]+)\)', t)] == [neg(H[s['K']][int(x)][0]) for x in nb]
    w = re.search(r'\(w_1,w_2,w_3\)=\(\\tfrac\{(\d+)\}(\d),\\tfrac\{(\d+)\}(\d),(\d+)\)', t)
    yield 'Proposition 4.4: weights', [F(int(w[1]), int(w[2])), F(int(w[3]), int(w[4])), F(int(w[5]))] == [F(s['weights'][x]) for x in nb]
    yield 'Proposition 4.4: points Q_1, Q_2, Q_3', [tuple(x/int(c) for x in num(a)) for a, c in re.findall(r'Q_\d=\\tfrac\{\(([-\d,\\ ]+)\)\}\{(\d+)\}', t)] == [q(s['marks'][x]) for x in nb]
    # Table 5
    half = [(ints(m[1]), int(m[2])) for m in re.finditer(r'\$([-\d,\\ ]+)\\mid(-?\d+)\$', table(tex, 'thirteen'))]
    m = re.search(r'half-space \$(-?\d+)x_1(-?\d+)x_2(-?\d+)x_3\\ge(-?\d+)\$', tex); N0, h0 = neg(tuple(map(int, m.group(1, 2, 3)))), -int(m[4])
    G = [(p, e) for p in ((0, 1, 2), (1, 2, 0), (2, 0, 1)) for e in ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))]
    act = lambda g, x: tuple(g[1][i]*x[g[0][i]] for i in range(3))
    PV = verts(half); hs0 = [(act(g, N0), h0) for g in G]; im = {frozenset(act(g, x) for x in PV) for g in G}
    H = halfspaces(13, from_file(load('thirteen_bodies'))); V = [frozenset(verts(list(h.values()))) for h in H]
    yield 'Table 5: the nine half-spaces give a bounded polytope P, the twelve images give P_0', len(half) == 9 and bounded(half) and bounded(hs0)
    yield 'Proposition 4.5: the 12 images of P and P_0 are the 13 bodies of data/thirteen_bodies.json', len(im) == 12 and len(set(V)) == 13 and set(V) == im | {frozenset(verts(hs0))}
    b = V.index(frozenset(PV)) if frozenset(PV) in V else -1; left = half[0:9:2]; T = [P for i in range(13) if b >= 0 and i != b for P in [contact(H, b, i)] if len(P) > 2]
    yield 'Table 5: P has 5 contact polygons, one in each plane of the left column', len(T) == 5 and all(sum(all(dot(N, x) == h for x in P) for P in T) == 1 for N, h in left)

tex = open('gf96.tex', encoding='utf-8').read()
if len(sys.argv) == 1:
    r = [(what, bool(ok)) for what, ok in checks(tex)]
    for what, ok in r: print('agrees  ' if ok else 'DIFFERS ', what)
    print('ALL AGREE' if all(ok for _, ok in r) else 'DIFFERENCES FOUND', ':', sum(ok for _, ok in r), 'of', len(r))
else:
    A = (('Table 1, offset of plane 14', '$4,\\ 6,\\ 19\\mid2$', '$4,\\ 6,\\ 19\\mid3$'), ('Table 1, asterisk of 05', '$05^*$ & $2,', '$05$ & $2,'), ('Table 2, product of neighbour 2', '-103,583,592', '-103,584,592'),
         ('Table 2, mark of neighbour 3', '(47,-56,43)', '(47,-55,43)'), ('Table 3, diameter of body 1', '$9.012$', '$9.013$'), ('Table 3, direction in the row of body 5', '$(-1,-1,1)$', '$(1,1,-1)$'),
         ('Table 4, offset of plane 34', '23\\mid7', '23\\mid8'), ('smallest diameter', '0.06996', '0.06995'), ('Proposition 4.4, point Q_2', '(465,', '(466,'), ('Proposition 4.4, weight w_2', '\\tfrac{31}3', '\\tfrac{32}3'),
         ('Table 5, offset of the first half-space', '\\mid446252', '\\mid446253'), ('half-space of P_0', 'x_3\\ge-446551', 'x_3\\ge-446552'))
    n = 0
    for name, old, new in A:
        assert tex.count(old) == 1, name
        bad = [what for what, ok in checks(tex.replace(old, new)) if not ok]; n += bool(bad)
        print('changed:', name, '->', 'DIFFERS: '+bad[0] if bad else 'NOT NOTICED')
    print('changes noticed:', n, 'of', len(A))
