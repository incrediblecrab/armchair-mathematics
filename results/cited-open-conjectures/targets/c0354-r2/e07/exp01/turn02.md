```python
from itertools import product
from math import comb, prod
from collections import Counter
from time import monotonic
import numpy as np

def benchmark(m,t):
    n=2*m+1
    H={a:sum(comb(a,j) for j in range((a+t)//2,a+1))
       for a in range(t,n-t+1,2)}
    return max((H[a]*H[b] << (n-a-b),a,b)
               for a in H for b in H if a+b<=n)

def pairpart(k,x,y,X,Y):
    h,l=np.maximum(x,y),np.minimum(x,y)
    H,L=np.maximum(X,Y),np.minimum(X,Y)
    # Downward closure in the two orientation bits allows opposite
    # orientations whenever either profile has its high count on the right.
    opp=(x<y)|(X<Y)
    a,c=np.where(opp,L,H),np.where(opp,H,L)
    s,r=h+a-k,l+c-k
    f,g=h-c,l-a
    pos=lambda v:np.maximum(v,0)
    return (pos(s)+pos(r),pos(-s)+pos(-r),pos(f)+pos(g),pos(-f)+pos(-g))

def bits(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")

def graph(m,t,d):
    sizes=(d,m-d,d,m-d)
    ts=(t,t-1,t,t)
    V=np.array(list(product(*(range(k+1) for k in sizes))),dtype=np.int16)
    S=[pairpart(sizes[j],V[:,j],V[:,j+2],V[:,j],V[:,j+2]) for j in (0,1)]
    V=V[np.logical_and.reduce([a+b>=c for a,b,c in zip(S[0],S[1],ts)])]
    w=np.array([prod(comb(k,int(i)) for k,i in zip(sizes,u)) for u in V],dtype=np.int64)
    ix=np.argsort(-w,kind="stable")
    V,w=V[ix],w[ix]
    full=(1<<len(V))-1
    tables=[]
    for j in (0,1):
        X,Y=V[:,j],V[:,j+2]
        tab={}
        for x,y in set(zip(map(int,X),map(int,Y))):
            S=pairpart(sizes[j],x,y,X,Y)
            tab[x,y]=tuple(bits(s>=i) for s,c in zip(S,ts)
                           for i in (range(1,c+1) if j==0 else range(c,0,-1)))
        tables.append(tab)
    U=list(map(tuple,V.tolist()))
    adj=[]
    for i,(x,y,z,h) in enumerate(U):
        row=full
        for a,b in zip(tables[0][x,z],tables[1][y,h]):
            row &= a|b
        assert row>>i&1
        adj.append(row^(1<<i))
    return U,w.tolist(),adj

def cover(W,adj):
    # A conflict class contributes at most one copy of its peel amount
    # to any compatible clique. Integers only, including the final bound.
    r=W.copy()
    live=(1<<len(r))-1
    total=nc=0
    while live:
        cand=live
        group=[]
        while cand:
            bit=cand&-cand
            v=bit.bit_length()-1
            group.append(v)
            cand &= ~(adj[v]|bit)
        amt=min(r[v] for v in group)
        total+=amt
        nc+=1
        for v in group:
            r[v]-=amt
            if not r[v]: live ^= 1<<v
    return total,nc

def orientations(u):
    O={u}
    for j in (0,1):
        if u[j]<u[j+2]:
            for v in list(O):
                w=list(v)
                w[j],w[j+2]=w[j+2],w[j]
                O.add(tuple(w))
    return O

def raw(u,v,b):
    w=v[2:]+v[:2]
    return (sum(max(0,x+y-k) for x,y,k in zip(u,v,b)),
            sum(max(0,k-x-y) for x,y,k in zip(u,v,b)),
            sum(max(0,x-y) for x,y in zip(u,w)),
            sum(max(0,y-x) for x,y in zip(u,w)))

def crosscheck(U,adj,m,t,d):
    b=(d,m-d,d,m-d)
    ts=(t,t-1,t,t)
    rng=np.random.default_rng(20261203+100*m+10*t+d)
    pairs=(product(range(len(U)),repeat=2) if len(U)<=35 else
           list(map(tuple,rng.integers(len(U),size=(75,2)).tolist()))+
           [(j,j) for j in rng.integers(len(U),size=10).tolist()])
    checks=0
    for i,j in pairs:
        ok=all(all(a>=z for a,z in zip(raw(u,v,b),ts))
               for u in orientations(U[i]) for v in orientations(U[j]))
        assert ok==(i==j or bool(adj[i]>>j&1)),(m,t,d,i,j)
        checks+=1
    return checks

start=monotonic()
params=[(14,2)]+[(m,t) for t in range(2,7) for m in range(t,19,2) if (m,t)!=(14,2)]
open_cases=[]
stats=Counter()
checks=0
for m,t in params:
    M,a,b=benchmark(m,t)
    h=(m+t)//2
    balanced=2*sum(comb(m,k) for k in range(h,m+1))**2
    bounds=[]
    for d in range(1,m//2+1):
        U,W,adj=graph(m,t,d)
        checks+=crosscheck(U,adj,m,t,d)
        P=[i for i,u in enumerate(U) if sum(u[:2])>=h and sum(u[2:])<=m-h]
        pmask=sum(1<<i for i in P)
        assert all(pmask & ~(adj[i]|(1<<i))==0 for i in P)
        assert 2*sum(W[i] for i in P)==balanced
        ub,nc=cover(W,adj)
        assert 2*ub>=balanced
        bounds.append(2*ub)
        if 2*ub>M:
            open_cases.append((m,t,d,2*ub-M))
        stats["partitions"]+=1
        stats["vertices"]+=len(U)
        stats["classes"]+=nc
        stats["closed"]+=int(2*ub<=M)
        stats["exact_product_ties"]+=int(balanced==2*ub==M)
        if (m,t)==(14,2):
            print("FOCAL d,vertices,classes,slice_bound",d,len(U),nc,ub,flush=True)
    print("m,t",m,t,"global",M,"balanced",balanced,"doubled cover range",min(bounds),max(bounds),
          "closed",sum(x<=M for x in bounds),"/",len(bounds),flush=True)
print("SUMMARY",dict(stats),"independent pair checks",checks,"open (m,t,d,excess)",open_cases,
      "seconds",round(monotonic()-start,2),flush=True)
```
