"""Decides the splits of a configuration from its planes alone; the certificates of the file are not read.
All contact polygons are computed with fractions. For a split let (N, q x N) run over the vertices q of the contact polygons
that cross the split. A relation with all coefficients positive among these vectors is found by a linear program in
floating-point arithmetic, turned into fractions and checked exactly, together with the rank 6 of the vectors.

Usage: python splits_from_planes.py FILE                  all splits
       python splits_from_planes.py FILE without X        control: the configuration without body X"""
import sys,json
import geometry as G
from fractions import Fraction as Q
import numpy as np
import scipy.linalg as sl
from scipy.optimize import linprog
def gens(C,P,S):
    out=[]
    for k,(i,j) in enumerate(C.pairs):
        if (i in S)!=(j in S) and len(P[k])>2:
            n=C.pl[k][:3]; N=n if i in S else tuple(-x for x in n)
            for v in P[k]: out.append(tuple(N)+G.cr(v,N))
    return out
def solve_exact(A,b):  # A: list of 6 columns
    n=6; M=[[Q(A[c][r]) for c in range(n)]+[Q(b[r])] for r in range(n)]
    for c in range(n):
        p=next((i for i in range(c,n) if M[i][c]!=0),None)
        if p is None: return None
        M[c],M[p]=M[p],M[c]; q=M[c][c]; M[c]=[x/q for x in M[c]]
        for i in range(n):
            if i!=c and M[i][c]!=0:
                f=M[i][c]; M[i]=[a-f*b_ for a,b_ in zip(M[i],M[c])]
    return [M[i][n] for i in range(n)]
def dual(g):
    """True if the vectors g span R^6 and an exact relation with all coefficients positive was found"""
    if G.rank(g)<6: return False
    A=np.array([[float(x) for x in r] for r in g]); sc=np.linalg.norm(A,axis=1); B=(A/sc[:,None]).T; m=len(g)
    # floating point: max t, B l = 0, l >= t, sum l = 1
    c=np.zeros(m+1); c[-1]=-1
    r=linprog(c,A_ub=np.hstack([-np.eye(m),np.ones((m,1))]),b_ub=np.zeros(m),A_eq=np.vstack([np.hstack([B,np.zeros((6,1))]),np.r_[np.ones(m),0][None]]),b_eq=np.r_[np.zeros(6),1],bounds=[(0,None)]*m+[(None,None)],method='highs')
    if r.status!=0 or r.x[-1]<1e-9: return False
    l=r.x[:m]/sc
    # six columns are solved for exactly, the other coefficients are fixed fractions
    _,_,piv=sl.qr(B*(r.x[:m]),pivoting=True)
    base=list(piv[:6]); rest=[i for i in range(m) if i not in base]
    g=[tuple(Q(x) for x in r_) for r_ in g]; lam=[None]*m
    for i in rest: lam[i]=Q(float(l[i])).limit_denominator(10**12) if l[i]>1e-6 else Q(float(l[i]))
    b=[-sum(lam[i]*g[i][t] for i in rest) for t in range(6)]
    s=solve_exact([g[i] for i in base],b)
    if s is None: return False
    for i,x in zip(base,s): lam[i]=x
    return all(type(x) is Q and x>0 for x in lam) and all(sum(lam[i]*g[i][t] for i in range(m))==0 for t in range(6))
def decide(C,bodies=None,P=None):
    """(number of splits with an exact positive relation, splits without one)"""
    bodies=list(range(C.n)) if bodies is None else bodies
    P=[C.patch(k) if set(C.pairs[k])<=set(bodies) else [] for k in range(len(C.pairs))] if P is None else P
    bad=[]; ok=0
    for m in range(1,2**(len(bodies)-1)):
        S={b for t,b in enumerate(bodies) if m>>t&1}
        if dual(gens(C,P,S)): ok+=1
        else: bad.append(sorted(S))
    return ok,bad
if __name__=='__main__':
    d=json.load(open(sys.argv[1])); d.pop('certificates',None); a=sys.argv[2:]; bodies=list(range(d['n'])); what=''
    if a and a[0]=='without': bodies.remove(int(a[1])); what=' without body '+a[1]
    C=G.Conf(d); P=[C.patch(k) if set(C.pairs[k])<=set(bodies) else [] for k in range(len(C.pairs))]
    print(sys.argv[1]+what); print('contact polygons',sum(len(p)>2 for p in P))
    ok,bad=decide(C,bodies,P); t=2**(len(bodies)-1)-1
    print('splits with an exact positive relation of rank 6:',ok,'of',t,'; splits without one:',len(bad))
    print('ALL SPLITS HAVE A CERTIFICATE' if not bad else 'NOT A LOCK BY THIS METHOD, first split: '+str(bad[0]))
