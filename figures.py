"""Draws the bodies of Figures 2 and 3 from the planes and compares the TikZ code with the code in gf96.tex.

Projections, visible faces, the order of the bodies and the hidden parts of the edges are computed with fractions: of two
bodies whose projections overlap, the one on the viewer's side of their separating plane is in front. The square roots and the
rounding to three decimals come at the end, when the coordinates are written. The labels of the bodies are not compared.

Usage: python figures.py            the four drawings
       python figures.py control    Figure 2(a) from another direction: must differ"""
import json,math,sys
from fractions import Fraction as F
from itertools import combinations
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
cr=lambda u,v:(u[1]*v[2]-u[2]*v[1],u[2]*v[0]-u[0]*v[2],u[0]*v[1]-u[1]*v[0])
det=lambda a,b,c:dot(a,cr(b,c))
def load(fn):
    d=json.load(open(fn)); n=d['n']; pl=dict(zip(combinations(range(n),2),d['planes']))
    H=[{} for _ in range(n)]
    for (i,j),p in pl.items():
        H[i][j]=(tuple(p[:3]),p[3]); H[j][i]=(tuple(-x for x in p[:3]),-p[3])
    return n,pl,H
def verts(hs):
    S={}
    hs=list(hs)
    for t in combinations(hs,3):
        (a1,h1),(a2,h2),(a3,h3)=t
        D=det(a1,a2,a3)
        if D==0: continue
        c1,c2,c3=cr(a2,a3),cr(a3,a1),cr(a1,a2)
        x=tuple(F(h1*c1[i]+h2*c2[i]+h3*c3[i])/D for i in range(3))
        if all(dot(a,x)<=h for a,h in hs): S[x]=1
    return list(S)
def facets(H):
    """dict neighbour-> ordered vertex loop, counterclockwise seen from outside"""
    V=verts(H.values()); out={}
    for q,(N,h) in H.items():
        P=[v for v in V if dot(N,v)==h]
        if len(P)>=3: out[q]=loop(P,N)
    return V,out
def loop(P,N):
    c=tuple(sum(p[i] for p in P)/len(P) for i in range(3))
    # sort by angle about N, exact comparator via halfplane
    import functools
    r=tuple(a-b for a,b in zip(P[0],c)); s=cr(N,r)
    def key(p):
        d=tuple(a-b for a,b in zip(p,c)); return dot(d,r),dot(d,s)
    def half(k): return 0 if (k[1]>0 or (k[1]==0 and k[0]>0)) else 1
    # d.s carries a positive factor, only signs are used
    def cmp(p,q):
        a,b=key(p),key(q)
        if half(a)!=half(b): return half(a)-half(b)
        z=a[0]*b[1]-a[1]*b[0]
        return -1 if z>0 else (1 if z<0 else 0)
    return sorted(P,key=functools.cmp_to_key(cmp))
def patch(H,i,j):
    N,h=H[i][j]; hs=[x for q,x in H[i].items() if q!=j]+[x for q,x in H[j].items() if q!=i]
    P=[]
    for (a2,h2),(a3,h3) in combinations(hs,2):
        D=det(N,a2,a3)
        if D==0: continue
        c1,c2,c3=cr(a2,a3),cr(a3,N),cr(N,a2)
        x=tuple(F(h*c1[t]+h2*c2[t]+h3*c3[t])/D for t in range(3))
        if all(dot(a,x)<=k for a,k in hs): P.append(x)
    P=list(set(P))
    return loop(P,N) if len(P)>=3 else P
def hull(P):
    P=sorted(set(P))
    def half(Q):
        o=[]
        for p in Q:
            while len(o)>1 and (o[-1][0]-o[-2][0])*(p[1]-o[-2][1])-(o[-1][1]-o[-2][1])*(p[0]-o[-2][0])<=0: o.pop()
            o.append(p)
        return o
    a=half(P); b=half(P[::-1]); return a[:-1]+b[:-1]
def inter(P,Q):
    "convex P meets interior of convex ccw Q in an open set"
    R=P
    for i in range(len(Q)):
        a,b=Q[i],Q[(i+1)%len(Q)]; s=lambda p:(b[0]-a[0])*(p[1]-a[1])-(b[1]-a[1])*(p[0]-a[0]); O=[]
        for k in range(len(R)):
            p,q=R[k],R[(k+1)%len(R)]; sp_,sq=s(p),s(q)
            if sp_>0: O.append(p)
            if sp_*sq<0: t=sp_/(sp_-sq); O.append((p[0]+t*(q[0]-p[0]),p[1]+t*(q[1]-p[1])))
        R=O
        if len(R)<3: return False
    return True
class Scene:
    def __init__(s,fn,d,up=(0,0,1),spread=0):
        s.n,s.pl,s.H=load(fn); s.d=d; e=cr(up,d); f=cr(d,e); s.e,s.f=e,f; s.le=math.sqrt(dot(e,e)); s.lf=math.sqrt(dot(f,f))
        s.B=list(range(s.n))
        s.V={};s.Fc={}
        for i in s.B: s.V[i],s.Fc[i]=facets(s.H[i])
        s.c={}
        for i in s.B:
            P=[patch(s.H,i,j) for j in s.H[i]]; P=[[sum(v[t] for v in p)/len(p) for t in range(3)] for p in P if len(p)>=3]
            s.c[i]=tuple(sum(p[t] for p in P)/len(P) for t in range(3))   # mean of contact centres, interior to the body
            assert all(dot(N,s.c[i])<h for N,h in s.H[i].values())
            if spread:
                m=lambda v:tuple(a+spread*b for a,b in zip(v,s.c[i]))
                s.V[i]=[m(v) for v in s.V[i]]; s.Fc[i]={q:[m(v) for v in P] for q,P in s.Fc[i].items()}
        s.O={i:hull([s.pr(v) for v in s.V[i]]) for i in s.B}
    def pr(s,x): return (F(dot(s.e,x)),F(dot(s.f,x)))
    def out(s,p,o=(0,0)): z=lambda t:("%.3f"%t).rstrip("0").rstrip(".").replace("-0.","-.").lstrip("0") if abs(t)>=.0005 else "0"; z2=lambda t:z(t) or "0"; return "(%s,%s)"%(z2(float(p[0])/s.le-o[0]),z2(float(p[1])/s.lf-o[1]))
    def front(s,i): return [j for j in s.B if j!=i and dot(s.H[i][j][0],s.d)>0 and inter(s.O[i],s.O[j])]
    def draw(s,col,o=(0,0),light=(1,2,4)):
        L=[]; ln=math.sqrt(dot(light,light)); E=[]
        for i in s.B:
            fr=s.front(i); fc=[]
            for q,P in s.Fc[i].items():
                N=s.H[i][q][0]
                if dot(N,s.d)<=0: continue
                # light in view coordinates
                nn=math.sqrt(dot(N,N)); nv=(dot(N,s.e)/s.le/nn,dot(N,s.f)/s.lf/nn,dot(N,s.d)/math.sqrt(dot(s.d,s.d))/nn)
                b=max(0,dot(nv,light)/ln); t=int(round(22+48*b))
                fc.append("\\fill[%s!%d]"%(col[i],t)+"--".join(s.out(s.pr(v),o) for v in P)+"--cycle;")
                for k in range(len(P)): E.append((i,P[k],P[(k+1)%len(P)],fr))
            c="".join("\\cp{"+"--".join(s.out(p,o) for p in s.O[j])+"}" for j in fr)
            L.append(("\\begin{scope}[eo]"+c if c else "")+"".join(fc)+("\\end{scope}" if c else ""))
        done=set()
        for i,a,b,fr in E:
            if (b,a) in done or (a,b) in done: continue
            done.add((a,b)); iv=[(F(0),F(1))]; A,B=s.pr(a),s.pr(b)
            for j in fr:
                lo,hi=F(0),F(1); Q=s.O[j]; em=False
                for k in range(len(Q)):
                    p,q=Q[k],Q[(k+1)%len(Q)]; z=lambda x:(q[0]-p[0])*(x[1]-p[1])-(q[1]-p[1])*(x[0]-p[0]); u,v=z(A),z(B)
                    if u<=0 and v<=0: em=True;break
                    if u<0: lo=max(lo,u/(u-v))
                    elif v<0: hi=min(hi,u/(u-v))
                if em or lo>=hi: continue
                iv=[y for x in iv for y in ((x[0],min(x[1],lo)),(max(x[0],hi),x[1])) if y[0]<y[1]]
            for lo,hi in iv:
                pt=lambda t:(A[0]+t*(B[0]-A[0]),A[1]+t*(B[1]-A[1]))
                L.append("\\draw"+s.out(pt(lo),o)+"--"+s.out(pt(hi),o)+";")
        return "\n".join(L)
COL=['blue','red','teal','orange','violet','olive','magenta','brown','cyan','lime','pink','purple','gray']
tex=open('gf96.tex',encoding='utf-8').read()
A=(('Figure 2(a), (c): eight bodies along (3,0,2)','eight_bodies',(3,0,2),0),('Figure 2(b): body i translated by 2 c_i','eight_bodies',(3,0,2),2),
   ('Figure 3(a): nine bodies, seen from the side of (-1,-1,-1)','nine_bodies',(-1,-1,-1),0),('Figure 3(b): thirteen bodies, seen from the side of (-1,-1,-1)','thirteen_bodies',(-1,-1,-1),0))
if len(sys.argv)>1: A=(('control: eight bodies along (3,0,1)','eight_bodies',(3,0,1),0),)
same=0
for name,fn,d,spread in A:
    code=Scene('data/'+fn+'.json',d,spread=spread).draw(COL); ok=code in tex; same+=ok
    print(name,': lines of code',len(code.split('\n')),', in the paper' if ok else ', NOT in the paper')
print('drawings equal to those in the paper:',same,'of',len(A))
