"""The signs used in the proof of Theorem 5.1, for all 2^10 choices of the ten signs in Lemma 5.2. The proof does not depend on
this program. Usage: python signs_five.py

A choice is one of [XYZ], [XZY] for each of the ten triples. phi(X,Y,U,V) is the sign of phi_XY at the point p_UV: by (P2) it is
0 if {X,Y} = {U,V}, + if only X is in {U,V}, - if only Y is (equation (1)); otherwise it is given by the choice."""
from itertools import combinations, permutations, product
L = 'ABCDE'
PT = list(combinations(L, 2)); TR = list(combinations(L, 3))
def reader(choice):
    """choice: triple in alphabetical order -> 1 for [XYZ], -1 for [XZY]"""
    def order(x, y, z):     # is [xyz] true?
        t = tuple(sorted((x, y, z))); even = (x, y, z) in (t, (t[1], t[2], t[0]), (t[2], t[0], t[1]))
        return choice[t] == (1 if even else -1)
    def phi(x, y, u, v):
        if x in (u, v) or y in (u, v): return (x in (u, v))-(y in (u, v))
        z = next(c for c in L if c not in (x, y, u, v)); return 1 if order(x, y, z) else -1
    return order, phi
step1 = step2 = arrows_only = cycles = 0
for signs in product((1, -1), repeat=10):
    order, phi = reader(dict(zip(TR, signs)))
    anticone = lambda x, y, q: all(phi(x, z, *q) < 0 for z in L if z not in (x, y))
    # Lemma 5.2: the three signs agree and give the three anticones
    for q in PT:
        X, Y, Z = (c for c in L if c not in q)
        if not order(X, Y, Z): Y, Z = Z, Y
        assert phi(X, Y, *q) == phi(Y, Z, *q) == phi(Z, X, *q) == 1 and anticone(X, Y, q) and anticone(Y, Z, q) and anticone(Z, X, q)
    empty = {x: [y for y in L if y != x and not any(anticone(x, y, q) for q in PT)] for x in L}
    if not all(empty.values()):
        # Step 1: some set, called E, has a point in each of its anticones
        for E in (x for x in L if not empty[x]):
            names = [g for g in permutations([c for c in L if c != E]) for A, B, C, D in [g] if order(E, B, C) and order(E, C, D) and order(E, D, B) and order(E, A, D)]
            assert names
            for A, B, C, D in names:
                assert anticone(E, B, (A, D)) and anticone(E, C, (A, B)) and anticone(E, D, (A, C)) and anticone(E, A, (B, C))
                assert phi(D, B, A, D) > 0 < phi(D, E, A, D)                                           # gamma > 0 at p_AD
                assert all(phi(D, A, *q) < 0 > phi(D, C, *q) for q in ((A, B), (A, C), (B, C)))        # gamma > 1
                assert phi(D, B, B, E) < 0 > phi(D, E, B, E)                                           # gamma < 0 at p_BE
        step1 += 1; continue
    # Steps 2 and 3: every choice of empty anticones is a five-cycle, and the points lie in the anticones of the table
    for pi in product(*(empty[x] for x in L)):
        p = dict(zip(L, pi)); g = ['A']
        while p[g[-1]] not in g: g.append(p[g[-1]])
        assert len(g) == 5 and p[g[-1]] == 'A'; cycles += 1
        A, B, C, D, E = g
        assert all(order(y, x, z) for x, y in p.items() for z in L if z not in (x, y))
        for x, y, q in ((E, D, (A, B)), (E, D, (A, C)), (B, E, (A, C)), (E, C, (A, D)), (B, E, (A, D)), (B, D, (A, E)), (E, C, (B, D)), (B, A, (C, D)), (E, B, (C, D))): assert anticone(x, y, q)
    step2 += 1
print('sign choices', step1+step2, ': contradiction in Step 1', step1, ', in Steps 2 and 3', step2, '; five-cycles', cycles)
# control: without the empty anticones the memberships of the table fail for some choices
fail = 0
for signs in product((1, -1), repeat=10):
    order, phi = reader(dict(zip(TR, signs))); anticone = lambda x, y, q: all(phi(x, z, *q) < 0 for z in L if z not in (x, y))
    A, B, C, D, E = L; fail += not all(anticone(x, y, q) for x, y, q in ((E, D, (A, B)), (B, E, (A, C)), (E, C, (B, D)), (B, A, (C, D))))
print('control, letters not named after a five-cycle: the table FAILS for', fail, 'of 1024 choices')
assert fail > 0
# Step 3 (iii): signs of kappa_1, kappa_2, kappa_3, mu, nu, not all 0
left = control = 0
for k1, k2, k3, mu, nu in product((-1, 0, 1), repeat=5):
    if not any((k1, k2, k3, mu, nu)): continue
    first = k1*mu >= 0 and any((k1 or mu, k3, nu, k2)); second = k1*nu <= 0 and any((k1 or nu, k2, k3, mu))
    if not (first or second):
        if mu*nu >= 0: left += 1
        else: control += 1
print('Step 3 (iii): sign patterns with mu nu >= 0 left over', left, '; control, with mu nu < 0: LEFT OVER', control)
assert left == 0 and control > 0
print('ALL SIGNS CONFIRMED')
