```python
from itertools import combinations
from functools import lru_cache

def bits(m):
    while m:
        u=m&-m
        yield u.bit_length()-1
        m^=u

def add(A,m):
    return [a|(((m>>i)&1)<<len(A)) for i,a in enumerate(A)]+[m]

def component(A,r,M):
    f=S=(1<<r)&M
    while f:
        nb=0
        for v in bits(f): nb|=A[v]
        f=nb&M&~S
        S|=f
    return S

def ispath(A):
    return sorted(a.bit_count() for a in A)==[1,1,2,2,2,2] and component(A,0,63)==63

@lru_cache(None)
def bad(k,code):
    A=[0]*k
    for bit,(i,j) in enumerate(combinations(range(k),2)):
        if code>>bit&1:
            A[i]|=1<<j
            A[j]|=1<<i
    if k==5:
        return [m for m in range(32) if ispath(add(A,m))]
    return [(m,t) for m in range(16) for t in range(16) if ispath(add(add(A,m),t))]

def tuples(A,k):
    for vs in combinations(range(len(A)),k):
        code=sum(((A[i]>>j)&1)<<p for p,(i,j) in enumerate(combinations(vs,2)))
        bans=bad(k,code)
        if bans: yield vs,bans

def traces_to_zero(A):
    n=len(A)
    masks=list(range(1<<(n-1),1<<n))
    for vs,bans in tuples(A,5):
        S=sum(1<<v for v in vs)
        forbidden={sum(1<<vs[j] for j in bits(p)) for p in bans}
        masks=[m for m in masks if m&S not in forbidden]
    return masks

def pairtable(A,masks):
    k=len(masks)
    poss=[(1<<k)-1]*k
    for vs,bans in tuples(A,4):
        pats=[sum(((m>>v)&1)<<p for p,v in enumerate(vs)) for m in masks]
        buckets=[0]*16
        for i,p in enumerate(pats): buckets[p]|=1<<i
        no=[0]*16
        for a,b in bans: no[a]|=buckets[b]
        for j,p in enumerate(pats): poss[j]&=~no[p]
    return poss

def cycles(A):
    n=len(A)
    def walk(p,avail):
        v=p[-1]
        cand=A[v]&avail
        if len(p)==5:
            for w in bits(cand&A[p[0]]):
                if p[1]<w: yield p+(w,)
            return
        if len(p)>1: cand&=~A[p[0]]
        for w in bits(cand):
            yield from walk(p+(w,),avail&~(1<<w)&(~A[v] if len(p)>1 else -1))
    for v in range(n):
        yield from walk((v,),((1<<n)-1)^((2<<v)-1))

def supports(A,a,b,r):
    n=len(A)
    S=component(A,r,((1<<n)-1)&~((1<<a)|(1<<b)|A[a]|A[b]))
    while S&(1<<r):
        bad=sum(1<<u for u in bits(S) if any(not (A[u]&S&~A[d]) for d in bits(A[u]&~S)))
        if not bad: return True
        S&=~bad
    return False

for name,pins in [('empty',[42,64,164,146,137,0]),('even',[42,85,242,489,0])]:
    A=[(1<<((i-1)%6))|(1<<((i+1)%6)) for i in range(6)]
    for m in pins: A=add(A,m)
    n=len(A)
    masks=traces_to_zero(A)
    poss=pairtable(A,masks)
    # With exactly two added vertices, a C6 through the zero pin requires
    # both additions to see it and miss each other. Enumerate these pairs.
    p6free=zero_on=all_on=seed_ok=all_ok=0
    best=(0,None)
    for i,m in enumerate(masks):
        J=add(A,m)
        for j in bits(poss[i]&~((1<<i)-1)):
            t=masks[j]
            H=add(J,t)
            p6free+=1
            cs=list(cycles(H))
            covered=set(v for C in cs for v in C)
            if n-1 not in covered: continue
            zero_on+=1
            if len(covered)<n+2: continue
            all_on+=1
            if not supports(H,1,2,5): continue
            seed_ok+=1
            supported={}
            for C in cs:
                for Q in (C,C[::-1]):
                    for k,v in enumerate(Q):
                        if v in supported: continue
                        q=Q[k:]+Q[:k]
                        if supports(H,q[1],q[2],q[5]): supported[v]=q
            if len(supported)>best[0]: best=(len(supported),(m,t,sorted(set(range(n+2))-supported.keys())))
            if len(supported)==n+2: all_ok+=1
    print(name,"P6-free pairs, zero on C6, all on C6, seed carrier, all roots carrier",
          p6free,zero_on,all_on,seed_ok,all_ok,"best (#roots,(m,t,unsupported))",best,flush=True)
```
