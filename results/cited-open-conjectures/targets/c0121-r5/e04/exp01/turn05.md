```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from random import Random
from time import monotonic

# Parametric support test: eliminate the split variables on the shared path.
# If every resulting inequality has kernel slope 0 or +/-1, integer Fourier-
# Motzkin elimination of the kernel parameter has no rounding, at ANY powers.
@lru_cache(None)
def triang(a,b):
    if b-a<=2: return ((),)
    result=[]
    for i in range(a+1,b):
        add=([(a,i)] if i>a+1 else [])+([(i,b)] if b>i+1 else [])
        for L in triang(a,i):
            for R in triang(i,b):
                result.append(tuple(sorted(tuple(add)+L+R)))
    return tuple(result)

def edge(a,b):
    return min(a,b),max(a,b)

def cross(A,B):
    a,b=A; c,d=B
    return a<c<b<d or c<a<d<b

def seeds(n):
    N=n+3; diags=[(a,b) for a,b in combinations(range(N),2) if 1<b-a<N-1]
    syms=[{(a,b):edge((f*a+k)%N,(f*b+k)%N) for a,b in diags}
          for f in (-1,1) for k in range(N)]
    if n<=9:
        unseen=set(triang(0,N-1))
        while unseen:
            T=unseen.pop()
            orb={tuple(sorted(g[x] for x in T)) for g in syms}
            unseen.difference_update(orb)
            yield T,len(orb)
    else:
        rng=Random(513098); seen=set()
        for it in range(600):
            v=list(range(N)); T=[]
            while len(v)>3:
                i=(rng.choice((0,len(v)-1)) if it%3==0 else rng.randrange(len(v)))
                T.append(edge(v[i-1],v[(i+1)%len(v)])); v.pop(i)
            orb={tuple(sorted(g[x] for x in T)) for g in syms}; key=min(orb)
            if key not in seen:
                seen.add(key); yield key,len(orb)

def geometry(T):
    n=len(T); N=n+3; idx=dict(zip(T,range(n))); B=[[0]*n for _ in T]
    for a,b,c in combinations(range(N),3):
        S=((a,b),(b,c),(a,c))
        if all(D in idx or D[1]-D[0] in (1,N-1) for D in S):
            for D,F in zip(S,S[1:]+S[:1]):
                if D in idx and F in idx:
                    i,j=idx[D],idx[F]; B[i][j]=1; B[j][i]=-1
    k=tuple(((-1)**a+(-1)**b)//2 for a,b in T)
    assert any(k) and all(sum(x*y for x,y in zip(r,k))==0 for r in B)
    arcs=[]
    for A in combinations(range(N),2):
        a,b=A
        def order(i):
            u,v=T[i]
            if not a<u<b: u,v=v,u
            return (u-a)%N+(a-v)%N
        P=tuple(sorted((i for i,D in enumerate(T) if cross(A,D)),key=order))
        if len(P)>=3:
            arcs.append((A,P,sum(1<<i for i in P)))
    return B,k,arcs

def slopes(B,k,P,Q):
    # All slope computations refer to h -> h+t*k. Reversing the global ideal
    # orientation is equivalent to complementing both factors' counts.
    S=tuple(i for i in P if i in Q); K=len(S)
    if tuple(i for i in Q if i in S)!=S: Q=Q[::-1]
    lower=[{0,k[i]} for i in S]; upper=[{0,k[i]} for i in S]
    worst=max(map(abs,k))
    for factor,R in enumerate((P,Q)):
        a=R.index(S[0]); b=a+K
        assert R[a:b]==S
        for i,j in zip(R,R[1:]):
            assert B[i][j] in (-1,1)
            if (i in S)==(j in S): worst=max(worst,abs(k[i]-k[j]))
        for side,priv in ((0,R[a-1] if a else None),(-1,R[b] if b<len(R) else None)):
            if priv is None: continue
            i=S[side]; increasing=B[priv][i]==1
            if factor==0:
                (lower if increasing else upper)[side].add(k[priv])
            else:
                (upper if increasing else lower)[side].add(k[i]-k[priv])
    # For any source j and destination i, the split u_i is bounded above
    # by upper_j plus the sum of forward upper-increment bounds j -> i.
    # Comparing this with every lower_i is necessary AND sufficient.
    for j in range(K):
        for step in (1,-1):
            slope=0
            for i in range(j,K if step==1 else -1,step):
                if i!=j:
                    v,w=S[i-step],S[i]
                    if B[v][w]==1: slope+=k[w]-k[v]
                worst=max(worst,abs(max(upper[j])+slope-min(lower[i])),
                          abs(min(upper[j])+slope-max(lower[i])))
    return worst

for n in (5,7,9,11):
    t0=monotonic(); counts=Counter(); weighted=Counter(); shape=Counter()
    seedreps=seedtotal=0; ex=None
    for T,size in seeds(n):
        seedreps+=1; seedtotal+=size
        B,k,arcs=geometry(T); kernel=sum(1<<i for i,x in enumerate(k) if x)
        for (A,P,I),(D,Q,J) in combinations(arcs,2):
            K=I&J
            if K.bit_count()<2 or I==K or J==K or cross(A,D): continue
            pinned=bool(kernel&~(I|J)); s=slopes(B,k,P,Q)
            counts[pinned,s]+=1; weighted[pinned,s]+=size
            shape[K.bit_count()]+=size
            if not pinned and s>1 and ex is None: ex=T,A,D,P,Q,k,s
    print("A",n,"exhaustive" if n<=9 else "deterministic sample",
          "seed representatives / labelled seeds",seedreps,seedtotal,
          "pair cases by (kernel pinned off union,max absolute slope)",dict(sorted(counts.items())),
          "labelled multiplicities",dict(sorted(weighted.items())),
          "eligible by overlap",dict(sorted(shape.items())),
          "first unresolved slope witness",ex,"seconds",round(monotonic()-t0,1),flush=True)
```
