"""Example 2.4 with its explicit numbers, in fractions: the prism, the plates and the boxes have disjoint interiors, the contacts of
the prism are where the text says, and the third component of p x n_i has one sign for all marks on the contacts with the boxes.
That the prism is immobile is proved by hand in the example. Usage: python prism_example.py"""
from fractions import Fraction as F
from itertools import combinations
n = [(F(0), F(-1)), (F(-1), F(0)), (F(3, 5), F(4, 5))]; perp = [(-a[1], a[0]) for a in n]
tri = [(-1, -1), (3, -1), (-1, 2)]
dot = lambda a, b: a[0]*b[0]+a[1]*b[1]
at = lambda i, s, t=0: (n[i][0]+s*perp[i][0]+t*n[i][0], n[i][1]+s*perp[i][1]+t*n[i][1])       # n_i + s n_i^perp + t n_i
third = lambda i, s: at(i, s)[0]*n[i][1]-at(i, s)[1]*n[i][0]                                   # third component of p x n_i
def boxes(lo, hi):
    """rectangles of the boxes in the horizontal plane, s from lo to hi, t from 0 to 1"""
    return [[at(i, s, t) for s in (lo, hi) for t in (0, 1)] for i in range(3)]
def apart(P, Q): return any(max(dot(e, p) for p in P) < min(dot(e, q) for q in Q) or max(dot(e, q) for q in Q) < min(dot(e, p) for p in P) for e in n+perp)
print('the n_i are unit vectors:', all(dot(a, a) == 1 for a in n), '; the lines n_i.x = 1 are the sides of the triangle:', [sum(dot(a, v) == 1 for v in tri) for a in n] == [2, 2, 2] and all(dot(a, v) <= 1 for a in n for v in tri))
print('4 n_1 + 3 n_2 + 5 n_3 = 0:', tuple(4*n[0][t]+3*n[1][t]+5*n[2][t] for t in range(2)) == (0, 0))
B = boxes(F(0), F(1, 2))
print('contacts with the boxes lie inside the sides:', all(dot(n[j], at(i, s)) < 1 for i in range(3) for s in (F(0), F(1, 2)) for j in range(3) if j != i),
      '; boxes outside the prism:', all(dot(n[i], q) >= 1 for i in range(3) for q in B[i]))
print('boxes pairwise disjoint:', all(apart(P, Q) for P, Q in combinations(B, 2)), '; between the plates and inside [-9,9]^2:', all(abs(c) <= 9 for P in B for q in P for c in q) and 0 < F(1, 10) < F(9, 10) < 1)
print('third component of p x n_i at s = 0, 1/4, 1/2:', [[str(third(i, s)) for s in (F(0), F(1, 4), F(1, 2))] for i in range(3)])
ok = all(third(i, F(0)) == 0 and third(i, F(1, 2)) == -F(1, 2) for i in range(3))         # the component is linear in s
print('NEGATIVE FOR EVERY MARK (0 < s < 1/2): no certificate' if ok else 'NOT ALWAYS NEGATIVE')
# (0,e3): velocity e3 x q, its product with the normal n_i out of the prism is the third component of q x n_i
print('(0,e_3) is a first-order motion of the prism:', all(third(i, s) <= 0 for i in range(3) for s in (F(0), F(1, 2))))
print('control, boxes with s from -1/2 to 1/2: third component at the ends', [[str(third(i, s)) for s in (-F(1, 2), F(1, 2))] for i in range(3)], ': NOT ALWAYS NEGATIVE' if any(third(i, -F(1, 2)) >= 0 for i in range(3)) else ': NEGATIVE')
