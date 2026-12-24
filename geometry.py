"""Exact geometry of polytopes given by half-spaces (fractions). Module of splits_from_planes.py, nine_data.py and slab_locks.py."""
from fractions import Fraction as Q
from itertools import combinations
def dot(a,b): return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
def cr(a,b): return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def det3(a,b,c): return dot(a,cr(b,c))
def solve3(r):  # common point of three planes (normal,rhs), or None
    (a,x),(b,y),(c,z)=r
    D=det3(a,b,c)
    if D==0: return None
    p=cr(b,c);q=cr(c,a);s=cr(a,b)
    return tuple(Q(x*p[i]+y*q[i]+z*s[i])/D for i in range(3))
def rank(rows):
    M=[[Q(x) for x in r] for r in rows]; r=0
    if not M: return 0
    for c in range(len(M[0])):
        p=next((i for i in range(r,len(M)) if M[i][c]!=0),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]
        for i in range(r+1,len(M)):
            if M[i][c]!=0:
                f=M[i][c]/M[r][c]; M[i]=[a-f*b for a,b in zip(M[i],M[r])]
        r+=1
        if r==len(M): break
    return r
class Conf:
    """configuration of a data file: planes of the pairs and additional half-spaces; certificates are not read"""
    def __init__(s,d):
        n=s.n=d['n']; s.pairs=list(combinations(range(n),2)); s.pl=[tuple(p) for p in d['planes']]
        assert len(s.pl)==len(s.pairs)
        if 'pairs' in d: assert [tuple(p) for p in d['pairs']]==s.pairs
        s.hs=[[] for _ in range(n)]   # list of (tag,normal,rhs): normal.x<=rhs
        for k,((i,j),(a,b,c,h)) in enumerate(zip(s.pairs,s.pl)):
            s.hs[i].append((k,(a,b,c),h)); s.hs[j].append((k,(-a,-b,-c),-h))
        for q,(i,a,b,c,h) in enumerate(d.get('cuts',[])): s.hs[i].append(('c%d'%q,(a,b,c),h))
    def inside(s,i,x): return all(dot(a,x)<=h for _,a,h in s.hs[i])
    def verts(s,i):
        V=set()
        for r in combinations(s.hs[i],3):
            x=solve3([(a,h) for _,a,h in r])
            if x is not None and s.inside(i,x): V.add(x)
        return sorted(V)
    def bounded(s,i):
        N=[a for _,a,_ in s.hs[i]]
        if rank(N)<3: return False
        for a,b in combinations(N,2):
            d=cr(a,b)
            if d==(0,0,0): continue
            for e in (d,tuple(-x for x in d)):
                if all(dot(a,e)<=0 for a in N): return False
        return True
    def patch(s,k):
        """vertices of the common part of the two bodies of pair k (three or more: a polygon with interior points)"""
        i,j=s.pairs[k]; a,b,c,h=s.pl[k]; n=(a,b,c)
        H=[(m,g) for t,m,g in s.hs[i]+s.hs[j] if t!=k]
        V=set()
        for (m,g),(m2,g2) in combinations(H,2):
            x=solve3([(n,h),(m,g),(m2,g2)])
            if x is not None and all(dot(m3,x)<=g3 for m3,g3 in H): V.add(x)
        return sorted(V)
