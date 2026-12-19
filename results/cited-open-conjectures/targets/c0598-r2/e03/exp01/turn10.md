```python
from itertools import combinations as C, product
from collections import Counter
from functools import lru_cache
from fractions import Fraction
from time import monotonic
from pysat.solvers import Minisat22
from pysat.card import CardEnc, EncType

# Stratify the unrestricted C6 search by maximum degree. Compute the
# exact largest BFS size budget consistent with core degrees and all
# core folds. This is an upper bound on order, not a game certificate.
def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def ring(h):
    return [(1<<i)|(1<<((i+1)%h))|(1<<((i-1)%h)) for i in range(h)]

def attach(A,t):
    n=len(A)
    return [m|(((t>>i)&1)<<n) for i,m in enumerate(A)]+[t|(1<<n)]

def has6(A):
    def dfs(v,k,m):
        return k==6 or any(dfs(w,k+1,m&~A[v]&~(1<<w)) for w in bits(m&A[v]))
    full=(1<<len(A))-1
    return any(dfs(v,1,full^(1<<v)) for v in range(len(A)))

def actions(h,opposite=False):
    return [tuple((a+s*i)%h for i in range(h))
            for a in ((0,3) if opposite else range(h)) for s in (-1,1)]

def maps(h,opposite=False):
    return [[sum(1<<p[i] for i in bits(m)) for m in range(1<<h)]
            for p in actions(h,opposite)]

def enumcores(d,h):
    A=ring(6)+[m<<6 for m in ring(h)]
    L=maps(6,True)
    R=actions(h)
    cols=[m for m in range(64) if not m&9 and m.bit_count()<=d-2
          and not has6(attach(ring(6),m))]
    seen=set()
    for word in product(cols,repeat=h):
        if not any(word) or word in seen:
            continue
        if any(sum((t>>i)&1 for t in word)>d-2 for i in (1,2,4,5)):
            continue
        seen.update(tuple(f[word[p[j]]] for j in range(h)) for f in L for p in R)
        B=A[:]
        for j,t in enumerate(word,6):
            B[j]|=t
            for i in bits(t):
                B[i]|=1<<j
        if not has6(B):
            yield "cross",word,B
    R=maps(h)
    for k,t,u in product((1,2,3),[m for m in range(1,64) if m==min(f[m] for f in L)],
                         [m for m in range(1,1<<h) if m==min(f[m] for f in R)]):
        if k==1:
            if t.bit_count()+u.bit_count()>d:
                continue
            B=attach(A,t|(u<<6))
        else:
            if 1+max(t.bit_count(),u.bit_count())>d:
                continue
            B=attach(A,t)
            for i in range(1,k):
                B=attach(B,(1<<(len(B)-1))|((u<<6) if i==k-1 else 0))
        if not has6(B):
            yield "bridge"+str(k),(t,u),B

@lru_cache(None)
def truth(n):
    allbits=(1<<(1<<n))-1
    W=[(allbits//((1<<(1<<v))+1))<<(1<<v) for v in range(n)]
    return allbits,W

def types(K,cap,d):
    n=len(K)
    V=range(n)
    full=(1<<n)-1
    allbits,W=truth(n)
    allowed=allbits^1
    for v in V:
        if not cap[v]:
            allowed&=~W[v]
    P=[[] for _ in range(6)]
    def walk(v,first,mask,avail,closed,k):
        P[k].append((first,mask,closed))
        if k<5:
            for w in bits(avail&K[v]):
                walk(w,first,mask|(1<<w),avail&~K[v]&~(1<<w),closed|K[w],k+1)
    for v in V:
        walk(v,v,1<<v,full^(1<<v),K[v],1)
    @lru_cache(None)
    def matches(yes,no):
        b=allbits
        for v in bits(yes):
            b&=W[v]
        for v in bits(no):
            b&=~W[v]
        return b

    # A P6 through a new vertex splits into 0+5, 1+4, or 2+3 old
    # vertices. In the last two cases its two arms are anticomplete.
    bylen=[0]*6
    for k in range(1,6):
        for v,m,c in P[k]:
            bylen[k]|=matches(1<<v,m^(1<<v))
    allowed&=~bylen[5]
    for k in (1,2):
        for u,um,uc in P[k]:
            for v,vm,vc in P[5-k]:
                if uc&vm:
                    continue
                ends=(1<<u)|(1<<v)
                allowed&=~matches(ends,(um|vm)^ends)
    T=[]
    for t in bits(allowed):
        j=t.bit_count()
        if j>d:
            continue
        ell=1+max(k for k in range(1,5) if (bylen[k]>>t)&1)
        w=1+(d-j)*sum((d-1)**i for i in range(5-ell))
        T.append((t,w,ell))
    return T

def bound(K,d):
    n=len(K)
    V=range(n)
    cap=[d+1-m.bit_count() for m in K]
    folds=[(u,v) for u in V for v in V if u!=v and not(K[u]&~(1<<u)&~K[v])]
    if any(not cap[u] for u,v in folds):
        return 'saturated',None
    T=types(K,cap,d)
    if any(not any(t>>u&1 and not (t>>v&1) for t,w,e in T) for u,v in folds):
        return 'inseparable',None
    # A type receives at most w vertices in a BFS forest rooted at K.
    # Split its weight equally across its core incidences to get a
    # rigorous, inexpensive ceiling before exact SAT optimization.
    upper=n+int(sum(cap[v]*max((Fraction(w,t.bit_count()) for t,w,e in T if t>>v&1),
                               default=Fraction(0)) for v in V))
    if upper<d+13:
        return 'weight ceiling',upper
    base=[]
    top=0
    z=[]
    for t,w,e in T:
        m=min(cap[v] for v in bits(t))
        vs=list(range(top+1,top+1+m))
        top+=m
        z.append(vs)
        base.extend([-b,a] for a,b in zip(vs,vs[1:]))
    for v in V:
        ls=[x for (t,w,e),vs in zip(T,z) if t>>v&1 for x in vs]
        if len(ls)>cap[v]:
            enc=CardEnc.atmost(lits=ls,bound=cap[v],encoding=EncType.seqcounter,top_id=top)
            top=max(top,enc.nv)
            base.extend(enc.clauses)
    for u,v in folds:
        base.append([vs[0] for (t,w,e),vs in zip(T,z) if t>>u&1 and not(t>>v&1)])
    weights=[]
    for (t,w,e),vs in zip(T,z):
        for x in vs:
            weights.append(x)
            for j in range(1,min(w,upper-n)):
                top+=1
                base.append([-top,x])
                weights.append(top)
    def can(order):
        target=order-n
        if target>len(weights):
            return False
        enc=CardEnc.atleast(lits=weights,bound=target,top_id=top,
                            encoding=EncType.seqcounter) if target>0 else None
        with Minisat22(bootstrap_with=base) as s:
            if enc:
                s.append_formula(enc.clauses)
            return s.solve()
    if not can(d+13):
        return 'packing',upper
    lo=d+13
    hi=upper
    while lo<hi:
        mid=(lo+hi+1)//2
        if can(mid):
            lo=mid
        else:
            hi=mid-1
    return 'survives',(lo,len(T),sum(e<5 and w>1 for t,w,e in T))

start=monotonic()
for d in (4,5):
    for h in (4,5,6):
        hist=Counter()
        ub=Counter()
        deep=Counter()
        survivors=[]
        for kind,word,A in enumcores(d,h):
            tag,info=bound(A,d)
            hist[kind,tag]+=1
            if tag=='survives':
                u,nt,nd=info
                ub[u]+=1
                deep[nd]+=1
                survivors.append((u,kind,word,nt,nd))
        print("degree",d,"missed hole",h,"core counts",dict(hist),
              "surviving abstract order ceilings",dict(sorted(ub.items())),
              "deep-capable type counts",dict(sorted(deep.items())),
              "highest ceilings (order bound,kind,masks,types,deep-capable)",
              sorted(survivors,reverse=True)[:5],"elapsed",round(monotonic()-start,1),flush=True)
```
