```python
from functools import lru_cache as cache
from itertools import combinations
from collections import Counter
from math import comb
from importlib.util import find_spec
from shutil import which
import numpy as np

print("tools", {s: bool(find_spec(s)) for s in ("igraph","pynauty","numba","pysat")},
      {s: which(s) is not None for s in ("g++","labelg","dreadnaut","bliss")}, flush=True)

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def parts(n,k,pair=False):
    if n==0:
        yield ()
        return
    for j in range(k,1 if pair else 0,-1):
        m=C(j,2) if pair else j
        if m<=n:
            for tail in parts(n-m,j,pair):
                yield (j,)+tail

@cache(None)
def profiles(n,q):
    ans=[]
    for D in parts(n,min(n-1,q-1)):
        for F in parts(C(n,2)-sum(C(k,2) for k in D),min(n-1,q-1),True):
            if len(F)<q or sum(F)>n*(q-2): continue
            P=sorted(F+tuple(k for k in D if k>=2),reverse=True)
            W=sum(k-1 for k in P)
            if sum(3-k for k in P)<3 or sum(3-k for k in F)+sum(2-k for k in D)<3: continue
            if P[0]+P[1]>n+1 or any(W<k-1+k*(n-k) for k in P): continue
            ans.append((D,F,W))
    return ans

@cache(None)
def capacities(n,q,D,F):
    ks=tuple(sorted(set(F), reverse=True))
    T=tuple(F.count(k) for k in ks)
    z=(0,)*len(T)
    if max(F)>len(D): return ()
    @cache(None)
    def rows(d,i,left):
        if i==len(ks): return ((),) if not left else ()
        k=ks[i]
        return tuple((x,)+v for x in range(min(left//(k-1),T[i])+1)
                     for v in rows(d,i+1,left-x*(k-1)))
    @cache(None)
    def cls(d):
        opts=[v for v in rows(d,0,n-d) if sum(v)<=q-2]
        out=set()
        def visit(j,left,u,c):
            if not left:
                out.add((u,tuple(sorted(c))))
                return
            for i in range(j,len(opts)):
                v=opts[i]
                w=tuple(x+y for x,y in zip(u,v))
                if all(x<=t for x,t in zip(w,T)):
                    visit(i,left-1,w,c+(q-sum(v),))
        visit(0,d,z,())
        return out
    @cache(None)
    def rec(i,left):
        if i==len(D): return {()} if left==z else set()
        out=set()
        for v,c in cls(D[i]):
            w=tuple(x-y for x,y in zip(left,v))
            if any(x<0 or x>t*(len(D)-i-1) for x,t in zip(w,T)): continue
            for tail in rec(i+1,w): out.add(tuple(sorted(c+tail)))
        return out
    return tuple(rec(0,tuple(k*t for k,t in zip(ks,T))))

@cache(None)
def pack(c,F):
    if len(c)>len(F) or sum(c)<sum(F) or c[0]<F[-1] or c[-1]<F[0]: return False
    @cache(None)
    def f(i,state):
        if len(F)-i<sum(y for x,y in state): return False
        if i==len(F): return True
        k=F[i]
        for j,(x,y) in enumerate(state):
            if x<k or (j and state[j-1]==state[j]): continue
            if f(i+1,tuple(sorted(state[:j]+((x-k,False),)+state[j+1:]))): return True
        return False
    return f(0,tuple((x,True) for x in c))

def flatrow(D,F,E,G):
    z=Counter()
    for k in D: z[k,0,1]+=1
    for k in E: z[0,k,1]+=1
    for k in F: z[k,1,0]+=1
    for k in G: z[1,k,0]+=1
    z[1,1,0]+=sum(D)*sum(E)-sum(F)-sum(G)
    return z

@cache(None)
def wt(a,b,i,j,h,r,s,e):
    N=i+j+h
    return sum((3-m+N*(m==N))*C(r,x)*C(a-r,i-x)*C(s,y)*C(b-s,j-y)
               for x in range(max(0,i-a+r),min(i,r)+1)
               for y in range(max(0,j-b+s),min(j,s)+1) if (m:=x+y+h*e)>=2)

for b in range(8,12):
    a=8
    R,B=profiles(a,b),profiles(b,a)
    pairs=[]
    for i,(D,F,U) in enumerate(R):
        for j,(E,G,V) in enumerate(B):
            if 2*(U+V)>a*b+a+b-3 or sum(F)+sum(G)>a*b: continue
            if (any(pack(c,G) for c in capacities(a,b,D,F))
                and any(pack(c,F) for c in capacities(b,a,E,G))): pairs.append((i,j))
    rows=[flatrow(*R[i][:2],*B[j][:2]) for i,j in pairs]
    types=sorted(set(t for row in rows for t in row))
    A=np.array([[row[t] for t in types] for row in rows],dtype=np.int64)
    keep=np.arange(len(rows))
    for i in range(a,-1,-1):
        for j in range(b,-1,-1):
            for h in (1,0):
                if i+j+h<3: continue
                v=np.array([wt(a,b,i,j,h,*t) for t in types],dtype=np.int64)
                keep=keep[(A[keep]@v)>=3*C(a,i)*C(b,j)]
    out=[pairs[k] for k in keep]
    print("b",b,"packing before/after summed Melchior",len(pairs),len(out),flush=True)
    for side,ids in [(R,{i for i,j in out}),(B,{j for i,j in out})]:
        shapes={tuple(sorted((k for k in side[i][0]+side[i][1] if k>=3),reverse=True)) for i in ids}
        print("  profiles",len(ids),"projective shapes by largest pencil",
              dict(sorted(Counter(max(s,default=2) for s in shapes).items())),flush=True)
    if b==11:
        print("  surviving red profiles (directions; finite crossing multiplicities)",
              [(R[i][0],dict(Counter(R[i][1]))) for i in sorted({i for i,j in out})],flush=True)
```
