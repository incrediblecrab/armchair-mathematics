```python
import tempfile, pathlib, sys
work = pathlib.Path(tempfile.mkdtemp(prefix="fourcol_"))
src = r'''
from fractions import Fraction as F
from functools import reduce
from math import gcd, lcm, inf
from heapq import heappush, heappop
import random
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog

# Edge (u,v,a,b) represents a privately subdivided path of length a*d+b.
def tube(H, seed, diagoffset=0, caps=(0,0), density=.5):
    R=random.Random(seed)
    ring=lambda i:[4*i+j for j in range(4)]
    bags=[ring(i)+ring(i+1) for i in range(H)]
    e={}
    def put(u,v,a,b): e[tuple(sorted((u,v)))]=(a,b)
    for i in range(H+1):
        for j in range(4):
            bit=int(R.random()<density)
            if i in (0,H): bit=int(j%2==(i==H))
            if 0<i<H and i==H//2: bit=0
            put(4*i+j,4*i+(j+1)%4,1,bit)
    for i in range(H):
        for j in range(4):
            put(4*i+j,4*(i+1)+j,1,int(R.random()<density))
    def split(face,j):
        u,v,w,x=face[j:]+face[:j]
        # With diagonal 2d-1, two unmarked sides would give a forbidden triangle.
        if diagoffset==-1:
            val=lambda s,t:e[tuple(sorted((s,t)))][1]
            if min(val(u,v)+val(v,w),val(w,x)+val(x,u))==0:return
        put(u,w,2,diagoffset)
    for i in range(H):
        for j in range(4):
            s=(j+1)%4
            split([4*i+j,4*i+s,4*(i+1)+s,4*(i+1)+j],R.randrange(2))
    for i,j in zip((0,H),caps):split(ring(i),j)
    return bags,[(u,v,a,b) for (u,v),(a,b) in e.items()]

def girths(edges,d):
    N=1+max(max(u,v) for u,v,_,_ in edges)
    adj=[[] for _ in range(N)]
    for i,(u,v,a,b) in enumerate(edges):
        w=a*d+b
        assert w>0
        adj[u].append((v,w,i));adj[v].append((u,w,i))
    def dist(s,t,p,skip):
        start=(s,0)
        q=[(0,*start)];best={start:0}
        while q:
            g,u,r=heappop(q)
            if best[u,r]!=g:continue
            if (u,r)==(t,p):return g
            for v,w,i in adj[u]:
                if i==skip:continue
                h=g+w;z=(r+w)%2 if p is not None else 0
                if h<best.get((v,z),inf):
                    best[v,z]=h;heappush(q,(h,v,z))
        return inf
    odd=min(dist(u,u,1,-1) for u in range(N))
    ordinary=inf
    for i,(u,v,a,b) in enumerate(edges):
        ordinary=min(ordinary,a*d+b+dist(u,v,0,i),a*d+b+dist(u,v,1,i))
    return ordinary,odd

def system(bags,edges,d,mode="chi"):
    # Last variable q: membership/palette for chi, or 1/d for projection.
    off=np.cumsum([0]+[1<<len(B) for B in bags]).tolist()
    q=off[-1]; n=q+1
    eq=([],[],[],[]);ub=([],[],[],[])
    def row(D,terms,rhs):
        I,J,V,B=D;r=len(B);B.append(rhs)
        for cols,v in terms:
            if not v:continue
            cols=list(cols);I.extend([r]*len(cols));J.extend(cols);V.extend([v]*len(cols))
    pats=[np.arange(1<<len(B)) for B in bags]
    masks=[{v:((P>>j)&1).astype(bool) for j,v in enumerate(B)} for B,P in zip(bags,pats)]
    def cols(i,mask):return pats[i][mask]+off[i]
    def cm(i,v):return cols(i,masks[i][v])
    if mode=="chi": A0,A1,K0,K1=1,0,0,1
    else:A0,A1,K0,K1=4,-1,2,-1
    row(eq,[(pats[0],1),([q],-A1)],A0)
    seen=set()
    for i,B in enumerate(bags):
        for v in B:
            if v not in seen:
                row(eq,[(cm(i,v),1),([q],-K1)],K0);seen.add(v)
        if i:
            S=sorted(set(B)&set(bags[i-1]))
            def groups(j):
                g=sum((masks[j][v].astype(int)<<s for s,v in enumerate(S)),np.zeros(len(pats[j]),dtype=int))
                return [cols(j,g==m) for m in range(1<<len(S))]
            for L,R in zip(groups(i-1),groups(i)):row(eq,[(L,1),(R,-1)],0)
    for u,v,a,b in edges:
        i=next(i for i,M in enumerate(masks) if u in M and v in M)
        z=cols(i,masks[i][u]&masks[i][v])
        if mode=="chi":
            L=a*d+b;r=L%2;s=L//2;mul=1;S0,S1=s,-2*s
        else:
            r=b%2;mul=2;S0,S1=a,b-r
        if r:row(ub,[(z,mul),([q],-S1)],S0)
        else:row(ub,[(z,-mul),([q],mul*K1-S1)],S0-mul*K0)
    row(ub,[([q],2)],1)
    def finish(D):
        I,J,V,B=D
        return coo_matrix((V,(I,J)),shape=(len(B),n),dtype=np.int64).tocsr(),np.array(B,dtype=np.int64)
    E,f=finish(eq);U,g=finish(ub)
    return E,f,U,g

def integers(x,lim):
    fr=[F(float(v)).limit_denominator(lim) if v else F(0) for v in x]
    den=reduce(lcm,(v.denominator for v in fr),1)
    return [v.numerator*(den//v.denominator) for v in fr],den

def prod(M,x):
    C=M.tocoo();out=[0]*M.shape[0]
    for i,j,v in zip(C.row.tolist(),C.col.tolist(),C.data.tolist()):
        if x[j]:out[i]+=v*x[j]
    return out

def solve(bags,edges,d,mode="chi",sign=-1):
    E,f,U,g=system(bags,edges,d,mode)
    c=np.zeros(E.shape[1],dtype=int);c[-1]=sign
    res=linprog(c,A_eq=E,b_eq=f,A_ub=U,b_ub=g,bounds=(0,None),method="highs-ds")
    if not res.success:return ("solver",res.status,res.message)
    primal=dual=None
    for lim in (10000,1000000,100000000):
        if primal is None:
            x,D=integers(res.x,lim)
            if min(x)>=0 and prod(E,x)==[int(v)*D for v in f] and all(a<=int(b)*D for a,b in zip(prod(U,x),g)):
                primal=F(sign*x[-1],D)
        if dual is None:
            y,D=integers(np.r_[res.eqlin.marginals,res.ineqlin.marginals],lim)
            s,t=y[:len(f)],y[len(f):]
            if max(t)<=0 and all(a+b<=int(v)*D for a,b,v in zip(prod(E.T,s),prod(U.T,t),c)):
                dual=F(sum(a*int(b) for a,b in zip(s,f))+sum(a*int(b) for a,b in zip(t,g)),D)
        if primal is not None and dual is not None:break
    return primal,dual,res.x[-1]
'''
(work/"tube4.py").write_text(src)
sys.path.insert(0,str(work))
from tube4 import *
print("module:",work,flush=True)
# Nine annular bands at the requested first parameter. Edges occur in three
# classes: d, d+1, 2d+offset. The central 4-cycle has length exactly 4d.
for offset in (0,-1,1):
    for seed,orientation in ((19,0),(41,1)):
        bags,edges=tube(9,seed,offset,(0,orientation))
        G,H=girths(edges,2)
        print("offset,seed,end-diagonal,girth,odd-girth:",offset,seed,orientation,G,H,flush=True)
        if H<9:continue
        lo,hi,p=solve(bags,edges,2)
        print("exact primal/dual for min(-p):",lo,hi,"chi_f:",-1/lo if lo is not None and lo==hi else None,"numeric p:",p,flush=True)
        if hi is not None and hi>F(-3,7):
            print("HIT: d=2; edge vector",edges,flush=True)
```
