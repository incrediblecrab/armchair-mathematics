```python
from fractions import Fraction as F
from math import inf, lcm
from heapq import heappush, heappop
from time import monotonic
import random
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# Self-contained: no files from earlier runs. An edge (u,v,a,b) is a
# private path of length a*d+b. Rings are in cyclic column order.
def tube(H, seed, off, ori, kind, density):
    R = random.Random(seed)
    ring = lambda i: list(range(4*i,4*i+4))
    bags = [ring(i)+ring(i+1) for i in range(H)]
    D = {}
    key = lambda u,v: tuple(sorted((u,v)))
    def put(u,v,a,b): D[key(u,v)] = a,b
    m = H//2
    for i in range(H+1):
        for j in range(4):
            b = int(R.random()<density)
            if i in (0,H): b = int(j%2==(i==H))
            if i==m or ("cube" in kind and i==m+1): b=0
            put(4*i+j,4*i+(j+1)%4,1,b)
    for i in range(H):
        for j in range(4):
            b = int(R.random()<density)
            put(4*i+j,4*i+4+j,1,0 if "cube" in kind and i==m else b)
    def split(face,j):
        u,v,w,x = face[j:]+face[:j]
        mark = lambda s,t: D[key(s,t)][1]
        if off==-1 and min(mark(u,v)+mark(v,w),mark(w,x)+mark(x,u))==0:
            return
        put(u,w,2,off)
    for i in range(H):
        for j in range(4):
            r=R.randrange(2); s=(j+1)%4
            if not ("cube" in kind and i==m):
                split([4*i+j,4*i+s,4*i+4+s,4*i+4+j],r)
    if "hub" not in kind:
        split(ring(0),0); split(ring(H),ori)
    if "double" in kind:
        assert H%2==0
        D={k:v for k,v in D.items() if max(k)//4<=m}
        rot=lambda u: 4*(H-u//4)+(u%4+1)%4
        for (u,v),val in list(D.items()):
            k=key(rot(u),rot(v))
            assert k not in D or val==D[k]
            D[k]=val
    if "hub" in kind:
        for i in (0,H):
            h=4*(H+1)+int(i==H); B=ring(i)+[h]
            if i==0: bags.insert(0,B)
            else: bags.append(B)
            for j,u in enumerate(ring(i)):
                shift=int(i==H)*(1 if "double" in kind else ori)
                put(u,h,1,0) if (j+shift)%2==0 else put(u,h,2,off)
    return bags,[(u,v,a,b) for (u,v),(a,b) in D.items()]

def girths(E, length, ordinary=True):
    N=max(max(u,v) for u,v,_,_ in E)+1
    adj=[[] for _ in range(N)]
    for i,(u,v,a,b) in enumerate(E):
        w=length(a,b); assert w>0
        adj[u].append((v,w,i)); adj[v].append((u,w,i))
    def dist(s,t,lift,skip):
        Q=[(0,s,0)]; best={(s,0):0}
        while Q:
            g,u,p=heappop(Q)
            if g!=best[u,p]: continue
            if u==t and p==int(lift): return g
            for v,w,i in adj[u]:
                if i==skip: continue
                z=(p+w)%2 if lift else 0
                if g+w<best.get((v,z),inf):
                    best[v,z]=g+w; heappush(Q,(g+w,v,z))
        return inf
    h=min(dist(u,u,True,-1) for u in range(N))
    g=min((length(a,b)+dist(u,v,False,i) for i,(u,v,a,b) in enumerate(E)),default=inf) if ordinary else None
    return g,h

# q=1/d, masses measured in units of d. For even d the path parity
# r=b mod 2 is fixed. Strong target (4d+1:2d), conjectured target
# (4d-1:2d-1); in both cases palette minus twice membership is 1/d.
def system(B,E,strong):
    ns=[1<<len(b) for b in B]; off=np.cumsum([0]+ns[:-1]); q=sum(ns)
    eq=([],[],[],[]); ub=([],[],[],[])
    def row(D,terms,rhs):
        I,J,V,L=D; i=len(L); L.append(rhs)
        for cols,v in terms:
            if not v: continue
            cols=list(cols); I.extend([i]*len(cols)); J.extend(cols); V.extend([v]*len(cols))
    pats=[np.arange(n) for n in ns]
    def C(i,mask): return off[i]+pats[i][mask]
    bits=[{v:(pats[i]&(1<<j))!=0 for j,v in enumerate(bag)} for i,bag in enumerate(B)]
    A1,K1=(1,0) if strong else (-1,-1)
    row(eq,[(off[0]+pats[0],1),([q],-A1)],4)
    seen=set()
    for i,bag in enumerate(B):
        for v in bag:
            if v not in seen:
                row(eq,[(C(i,bits[i][v]),1),([q],-K1)],2); seen.add(v)
        if i:
            seam=sorted(set(bag)&set(B[i-1]))
            def groups(t):
                codes=sum((bits[t][v].astype(int)<<j for j,v in enumerate(seam)),np.zeros(ns[t],int))
                return [C(t,codes==s) for s in range(1<<len(seam))]
            for L,R in zip(groups(i-1),groups(i)): row(eq,[(L,1),(R,-1)],0)
    for u,v,a,b in E:
        i=next(i for i,X in enumerate(bits) if u in X and v in X)
        z=C(i,bits[i][u]&bits[i][v]); r=b%2
        if r: row(ub,[(z,2),([q],r-b)],a)
        else: row(ub,[(z,-2),([q],2*K1-b)],a-4)
    row(ub,[([q],2)],1)
    def mat(D):
        I,J,V,L=D
        return coo_matrix((V,(I,J)),shape=(len(L),q+1),dtype=np.int64).tocsr(),np.array(L,dtype=np.int64)
    A,f=mat(eq); U,g=mat(ub)
    return A,f,U,g

def integerize(vec,limit):
    v=[F(float(z)).limit_denominator(limit) if z else F(0) for z in vec]
    D=lcm(*(x.denominator for x in v))
    return [x.numerator*(D//x.denominator) for x in v],D

def prod(A,x):
    T=A.tocoo(); out=[0]*A.shape[0]
    for i,j,z in zip(T.row.tolist(),T.col.tolist(),T.data.tolist()):
        if x[j]: out[i]+=z*x[j]
    return out

def endpoint(S,sign):
    A,f,U,g=S
    c=np.zeros(A.shape[1],int); c[-1]=sign
    res=linprog(c,A_eq=A,b_eq=f,A_ub=U,b_ub=g,bounds=(0,None),method="highs-ds")
    if not res.success: return "uncertified solver status "+str(res.status)
    for lim in (1000,100000,10000000):
        x,D=integerize(res.x,lim)
        if min(x)<0 or prod(A,x)!=[int(t)*D for t in f] or any(z>int(t)*D for z,t in zip(prod(U,x),g)): continue
        q=F(x[-1],D)
        if (sign==1 and q==0) or (sign==-1 and q==F(1,2)): return q
        y,D=integerize(np.r_[res.eqlin.marginals,res.ineqlin.marginals],lim)
        s,t=y[:len(f)],y[len(f):]
        if max(t)<=0 and all(a+b<=int(v)*D for a,b,v in zip(prod(A.T,s),prod(U.T,t),c)):
            val=F(sum(a*int(b) for a,b in zip(s,f))+sum(a*int(b) for a,b in zip(t,g)),D)
            if val==sign*q: return q
    return "uncertified reconstruction"

cases=[(9,s,o,r,"plain",.5) for o in (0,-1,1) for s,r in ((19,0),(41,1))]
cases += [(H,s,o,r,t,p) for H,s,o,r,t,p in [
    (9,3,0,1,"cube",.2),(9,11,-1,0,"cube",.8),
    (9,23,1,0,"hub",.4),(9,37,0,1,"cube-hub",.7),
    (8,43,-1,1,"double",.6),(8,47,0,1,"double-hub",.25),
    (8,53,1,0,"double",.3),(8,59,1,1,"double-hub",.75),
    (6,61,-1,1,"double-hub",.5),(7,67,-1,1,"cube-hub",.5)]]
start=monotonic()
for case in cases:
    B,E=tube(*case)
    base,_=girths(E,lambda a,b:a)
    g,h=girths(E,lambda a,b:2*a+b)
    _,h4=girths(E,lambda a,b:4*a+b,False)
    print("case",case,"min cycle slope, g(2), odd(2), odd(4):",base,g,h,h4,flush=True)
    if h>=9:
        for strong in [True,False]:
            S=system(B,E,strong)
            ends=[endpoint(S,s) for s in (1,-1)]
            print("  exact q projection", "strong" if strong else "conjectured",*[str(v) for v in ends],flush=True)
            if ends==[F(0),F(1,2)]: break
            if not strong and all(isinstance(z,F) for z in ends):
                for d in range(2,202,2):
                    if not ends[0]<=F(1,d)<=ends[1]:
                        _,hd=girths(E,lambda a,b:a*d+b,False)
                        if hd>4*d:
                            print("HIT: d,odd-girth,full edge vector",d,hd,E,flush=True);break
    if monotonic()-start>235: break
```
