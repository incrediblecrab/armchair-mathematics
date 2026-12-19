```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import gcd, prod
import os, pickle

# Self-contained: do not rely on the working directory being importable,
# or on any file from an earlier run having persisted.
S = (0,1,11,13,20,29,30,37,45,48,51,52,56)
H = (0,1,2,5,7,12,15,22,26,35,40,51)
old6 = (0,1,11,13,30,45)
special4 = (0,3,8,35)
P = (11,13,17,19,23,29,31,37,41,43,47)
def norm(T):
    return tuple(i-T[0] for i in T)
def rev(T):
    return tuple(T[-1]-i for i in T[::-1])
def canon(T):
    T=norm(T); g=gcd(*T)
    T=tuple(i//g for i in T)
    return min(T,rev(T))
def forbidden(U,T):
    # All affine copies, including those with a nonunit integral scale.
    U=set(U)
    for V in (T,rev(T)):
        for k in range(1,(max(U)-min(U))//V[-1]+1):
            for j in U:
                if all(j+k*v in U for v in V[1:]): return True
    return False
def accept(U):
    return not forbidden(U,special4) and not forbidden(U,old6)

@lru_cache(None)
def primes(n):
    n=abs(n); out=[]; d=2
    while d*d<=n:
        if n%d==0:
            out.append(d)
            while n%d==0: n//=d
        d+=1
    if n>1: out.append(n)
    return tuple(out)
def insert(B,v):
    while v:
        k=v.bit_length()-1
        if k not in B:
            B[k]=v
            return True
        v^=B[k]
    return False

# Split quintic Kummer map: five local squareclasses of product 1,
# hence four independent global coordinates. Impose only orthogonality
# to locally witnessed classes; an incomplete local span is conservative.
@lru_cache(None)
def descent(T):
    L=prod(T[1:]); E=tuple(-(L//i) for i in T[1:])
    G=(-1,)+tuple(sorted({2}|{p for a,b in combinations(T,2) for p in primes(b-a)}))
    m=len(G); eq={}; dims=[]
    known=[]
    for e in E:
        v=[e-f for f in E]; v[E.index(e)]=prod(n for n in v if n)
        known.append(v)
    known.append([-e for e in E])
    for p in G:
        b=1 if p==-1 else 3 if p==2 else 2
        target=2 if p==-1 else 6 if p==2 else 4
        sq={x*x%p for x in range(1,p)} if p>2 else set()
        @lru_cache(None)
        def sc(n):
            assert n
            if p==-1: return int(n<0)
            k=0
            while n%p==0: n//=p; k+=1
            if p==2: return ((k&1)<<2)|((((n*n-1)//8)&1)<<1)|(((n-1)//2)&1)
            return ((k&1)<<1)|int(n%p not in sq)
        def hil(a,b):
            if p==-1: return a&b
            if p==2: return ((a&b)^((a>>2)&(b>>1))^((b>>2)&(a>>1)))&1
            return (((a>>1)*(b>>1)*((p-1)//2))^((a>>1)*b)^((b>>1)*a))&1
        tab=[sum(hil(sc(g),z)<<j for j,g in enumerate(G)) for z in range(1<<b)]
        loc={}
        def add(vals):
            c=[sc(v) for v in vals]
            if c[0]^c[1]^c[2]^c[3]^c[4]: return
            if insert(loc,sum(v<<(i*b) for i,v in enumerate(c))):
                insert(eq,sum((tab[c[i]]^tab[c[4]])<<(i*m) for i in range(4)))
        for v in known: add(v)
        if p>0 and len(loc)<target:
            F=[(4 if p==2 else 1)*e for e in E]
            def vp(n):
                k=0
                while n%p==0: n//=p; k+=1
                return k
            depth=max(vp(a-b) for a,b in combinations(F,2))+(6 if p==2 else 2)
            step=1
            for k in range(depth+1):
                for e in sorted({f%(step*(8 if p==2 else p)) for f in F}|set(F)):
                    for j in range(1,9 if p==2 else p):
                        z=e+j*step
                        if z not in F: add([z-f for f in F])
                        if len(loc)==target: break
                    if len(loc)==target: break
                if len(loc)==target: break
                step*=p
        assert len(loc)<=target
        dims.append(len(loc)); sc.cache_clear()
    return 4*m-len(eq)-4,G,len(eq),tuple(dims)

@lru_cache(None)
def affine(T,p):
    if len({i%p for i in T})!=6: return frozenset()
    sq={x*x%p for x in range(1,p)}
    return frozenset(t for t in range(p)
                     if len({(t+i)%p in sq for i in T if (t+i)%p})<=1)

near=set()
for V in list(combinations(S,12))+[H,rev(H)]:
    for j in range(V[-1]-56,V[0]+57):
        if j in V: continue
        U=norm(tuple(sorted(V+(j,))))
        if accept(U): near.add(U)
def split(U):
    return U[:6],U[7],norm(U[7:])
freq=Counter(T for U in near for T in (U[:6],norm(U[7:])))
print("reference (rank upper bound, generators, equation rank, local dims)",
      descent(old6),flush=True)
print("near-edit sets",len(near),"distinct outer blocks",len(freq),flush=True)
print("outer rank bounds",sorted(Counter(descent(T)[0] for T in freq).items()),flush=True)
def joint(A,d,B):
    for p in P:
        DA=affine(A,p); DB=affine(B,p)
        if not DA or not DB: continue
        DB=frozenset((t-d)%p for t in DB)
        if not DA&DB: yield p,tuple(sorted(DA)),tuple(sorted(DB))

rows=[]
for U in sorted(near):
    A,d,B=split(U)
    for side,T in enumerate((A,B)):
        if descent(T)[0]>1: continue
        for p,da,db in joint(A,d,B):
            rows.append((p,U,side,T,da,db))
print("near pairs with disjoint nonempty finite projections and rank <=1:",len(rows))
for row in sorted(rows)[:12]: print("near",row)
print(flush=True)

# Secondary pool: both individual blocks must already occur in the
# reported old survivor or in a real progression (allow reflection).
# Pair only compact blocks, leaving room for a seventh hit.
pool={V for base in (S,H) for J in combinations(base,6)
      for V in (norm(J),rev(J)) if V[-1]<=36 and accept(V)}
tested=Counter(); ex={}
for A in sorted(pool,key=lambda T:(T[-1],T)):
    opportunities=[]
    for p in P:
        da=affine(A,p)
        if not da: continue
        for B in pool:
            db=affine(B,p)
            if not db: continue
            for d in range(A[-1]+2,57-B[-1]):
                ds=frozenset((v-d)%p for v in db)
                if da&ds: continue
                opportunities.append((p,d,B,tuple(sorted(da)),tuple(sorted(ds))))
    if not opportunities: continue
    r=descent(A)[0]; tested[r]+=1
    if r>1: continue
    for p,d,B,da,db in sorted(opportunities):
        if (A,p) in ex: continue
        for h in range(A[-1]+1,d):
            U=A+(h,)+tuple(d+i for i in B)
            if accept(U):
                ex[A,p]=(U,A,d,B,p,da,db,descent(A))
                break
print("individually inherited pool",len(pool),"opportunity rank histogram",sorted(tested.items()))
print("rank<=1 anchor/prime examples passing exceptional-four and old-six cuts",len(ex))
for row in sorted(ex.values(),key=lambda z:(z[4],z[1][-1],z[0]))[:20]: print("pool",row)
```
