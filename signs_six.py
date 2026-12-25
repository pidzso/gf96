"""The signs in Steps 2 and 3 of the proof of Theorem 6.1. The proof does not depend on this program. Usage: python signs_six.py"""
import itertools, random
from fractions import Fraction as Fr
S = (-1, 0, 1)
sg = lambda v: (v > 0) - (v < 0)

# --- Theorem 6.1, Step 2: signs of (N1,N3,P1,P2,Q2,Q3,h,k,l), with a,b,c > 0 in (3).
# a <= b between a number of sign s and one of sign t is possible iff s <= t.
def chain(immobile):
    good = []
    for N1, N3, P1, P2, Q2, Q3, h, k, l in itertools.product(S, repeat=9):
        if not (h <= N3 and N1 <= h and k <= P1 and P2 <= k and l <= Q2 and Q3 <= l):
            continue
        if immobile and ((N3 >= 0 >= Q3) or (P1 >= 0 >= N1) or (Q2 >= 0 >= P2)):
            continue
        good.append((N1, N3, P1, P2, Q2, Q3, h, k, l))
    return good
g = chain(True)
print('Step 2: sign patterns of (N1,N3,P1,P2,Q2,Q3,h,k,l) left', g)
assert set(g) == {(1,) * 9, (-1,) * 9}
print('  control, without the assumption that no body can move: PATTERNS LEFT', len(chain(False)))
assert len(chain(False)) > 2

# --- Theorem 6.1, Step 3: signs at a common point p of Z and X, on random exact data, both signs eps,
# and the cyclic images by explicit index maps.
def cross(a, b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
rnd = random.Random(5)
def F(): return Fr(rnd.randint(1, 60), rnd.randint(1, 12))
cnt = {1: 0, -1: 0}
bad_control = 0
for _ in range(60000):
    eps = rnd.choice((1, -1))
    N1, N3, h = eps*F(), eps*F(), eps*F()
    p1, p3 = F(), F()
    N2 = rnd.choice((1, -1))*F()
    p2 = (h - N1*p1 - N3*p3)/N2
    N, p = (N1, N2, N3), (p1, p2, p3)
    c = cross(p, N)
    ok = sg(c[2]) == sg(N2) and sg(c[0]) == -sg(N2)
    if N1*p1 <= h <= N3*p3:
        cnt[eps] += 1
        assert N2*p2*eps < 0 and ok
        # cyclic images: indices 3,1,2 -> 1,2,3 -> 2,3,1
        sh = lambda v: (v[2], v[0], v[1])
        q, P = sh(p), sh(N)
        assert (P[0], P[1], P[2]) == (N3, N1, N2)
        d = cross(q, P)
        assert sg(d[0]) == sg(P[2]) and sg(d[1]) == -sg(P[2])
        r, Q = sh(q), sh(P)
        assert (Q[1], Q[2], Q[0]) == (N3, N1, N2)
        d = cross(r, Q)
        assert sg(d[1]) == sg(Q[0]) and sg(d[2]) == -sg(Q[0])
        # velocities of Z: N.(e3 x p) = (p x N)_3 and -Q.(e3 x r) = -(r x Q)_3
        e3 = (0, 0, 1)
        dot = lambda a, b: sum(x*y for x, y in zip(a, b))
        assert dot(N, cross(e3, p)) == cross(p, N)[2]
        assert -dot(Q, cross(e3, r)) == -cross(r, Q)[2]
    elif not ok:
        bad_control += 1
print('Step 3: random points with the inequalities, epsilon = 1 and -1, all signs confirmed:', cnt[1], cnt[-1], '; control, without the inequalities: the rule FAILS at', bad_control)
assert min(cnt.values()) > 500 and bad_control > 0

# the same rule by signs alone: both terms of (p x N)_3 = p1 N2 - p2 N1 and of (p x N)_1 = p2 N3 - p3 N2
for eps, n2 in itertools.product((1, -1), repeat=2):
    p1 = p3 = 1; n1 = n3 = eps; p2 = -eps*n2      # signs: p1, p3 > 0, N1 and N3 have the sign eps, p2 that of -eps N2
    assert sg(p1*n2) == sg(-p2*n1) == n2 and sg(p2*n3) == sg(-p3*n2) == -n2
print('Step 3: the two terms of (p x N)_3 have the sign of N2, those of (p x N)_1 the sign of -N2, for all four sign choices')
print('ALL SIGNS CONFIRMED')
