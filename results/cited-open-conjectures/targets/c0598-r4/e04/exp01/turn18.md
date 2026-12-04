```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import reduce, lru_cache
from operator import or_, and_
from collections import Counter, defaultdict

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def add(A,m):
    return tuple(a|((m>>i&1)<<len(A)) for i,a in enumerate(A))+(m,)

# Independent local extension test. Generate the 360 labeled six-vertex
# paths; split their edge decisions into internal and exterior decisions.
def table(k):
    E=list(combinations(range(k),2))
    ans=defaultdict(set)
    for p in permutations(range(6)):
        if p[0]>p[-1]:continue
        edges={tuple(sorted(t)) for t in zip(p,p[1:])}
        if k==4 and (4,5) not in edges:continue
        internal=sum(1<<j for j,t in enumerate(E) if t in edges)
        ans[internal].add(tuple(sum(1<<v for v in range(k) if (v,i) in edges)
                                for i in range(k,6)))
    return ans
tab4,tab5=table(4),table(5)

def signatures(A,k):
    E=list(combinations(range(k),2))
    for U in combinations(range(len(A)),k):
        g=sum(1<<j for j,(s,t) in enumerate(E) if A[U[s]]>>U[t]&1)
        yield U,g

@lru_cache(None)
def one(A):
    n=len(A);full=(1<<(1<<n))-1
    cols=[(full//((1<<(1<<i))+1))<<(1<<i) for i in range(n)]
    valid=full
    for U,g in signatures(A,5):
        for (u,) in tab5[g]:
            z=full
            for i,v in enumerate(U):z&=cols[v] if u>>i&1 else ~cols[v]
            valid &= ~z
    return valid

def geometry(A):
    n=len(A)
    masks=tuple(bits(one(A)))
    col=[sum(1<<(n+i) for i,m in enumerate(masks) if m>>v&1) for v in range(n)]
    ext=((1<<len(masks))-1)<<n
    adj=[a|1<<v|col[v] for v,a in enumerate(A)]+[ext|m for m in masks]
    for U,g in signatures(A,4):
        pairs=tab4[g]
        if not pairs:continue
        cubes={}
        for u,v in pairs:
            for t in (u,v):
                if t in cubes:continue
                z=ext
                for j,i in enumerate(U):z&=col[i] if t>>j&1 else ~col[i]
                cubes[t]=z
        for u,v in pairs:
            if cubes[v]:
                for j in bits(cubes[u]):adj[j]&=~cubes[v]
    assert all(a>>i&1 for i,a in enumerate(adj))
    return masks,adj

def core(h,c,s,e):
    base=tuple(1<<((i-1)%h)|1<<((i+1)%h) for i in range(h))
    A=add(add(base,0),1<<h)
    ss=[1<<h,1<<(h+1)]
    pairs=list(combinations(range(len(c)),2))
    for j,m in enumerate(c):
        assert one(A)>>(m|3<<h|sum(1<<(h+2+i) for i in range(j)
                                      if e>>pairs.index((i,j))&1))&1
        A=add(A,m|3<<h|sum(1<<(h+2+i) for i in range(j) if e>>pairs.index((i,j))&1))
        ss[s>>j&1]|=1<<(h+2+j)
    return A,tuple(ss)

def witnesses(A,h,ss):
    need=[1<<(h+t) for t in (0,1) if ss[t].bit_count()>1]
    def visit(X,j):
        if j==len(need):
            yield X
            return
        ok=one(X)
        for t in range(1<<h):
            for e in range(1<<j):
                w=need[j]|t|e<<len(A)
                if ok>>w&1:yield from visit(add(X,w),j+1)
    yield from visit(A,0)

def domain(A,h,q,ss,ms,adj,uniform,cap):
    n=len(A);H=(1<<h)-1;B=ss[0]|ss[1];old=B.bit_length()
    anchors=3<<h;hitters=B^anchors
    named=[A[i]&H for i in bits(hitters)]
    missing=[H^reduce(or_,t,0) for t in combinations(named,q-2)]
    pot=hitpot=0
    for i,m in enumerate(ms,n):
        if m>>old or (m&H).bit_count()>cap or any(m&u==u for u in missing):continue
        if not any((m&s)==s for s in ss):continue
        if uniform and not m&H and m&hitters!=hitters:continue
        pot|=1<<i
        if m&H:hitpot|=1<<i
    valid=(1<<len(adj))-1
    for i,m in enumerate(ms,n):
        if not m&B and not adj[i]&pot:valid^=1<<i
        elif uniform and not m&H:
            if (m&anchors and m&hitters!=hitters) or (not m&hitters and not adj[i]&hitpot):
                valid^=1<<i
    return valid

@lru_cache(None)
def layout(n):
    C=tuple(combinations_with_replacement(range(n),3)); L={c:i for i,c in enumerate(C)}
    T=tuple((x,y,z) for x in range(n) for y,z in combinations_with_replacement(range(n),2))
    S=tuple((x,y,z) for x,y in combinations_with_replacement(range(n),2) for z in range(n))
    return C,L,T,{c:i for i,c in enumerate(T)},S,{c:i for i,c in enumerate(S)}

def horizons(A,adj,valid,h,side_end,dests):
    n=len(A);v=tuple(dests)
    C,L,T,TL,S,SL=layout(len(v))
    D=[[j for j,w in enumerate(v) if i==j or A[u]>>w&1] for i,u in enumerate(v)]
    W=[valid&~(adj[v[x]]|adj[v[y]]|adj[v[z]]) for x,y,z in C]
    # Require the INITIAL triple to use only hole + named biclique,
    # even when the subsequent moves can use an anchor-private witness.
    starts=[i for i,(x,y,z) in enumerate(C) if v[z]<side_end]
    layers=None
    for d in range(50):
        wins=[tuple(v[t] for t in C[j]) for j in starts if not W[j]]
        if wins:return d,wins
        if layers is None:
            layers=([tuple(L[tuple(sorted((i,y,z)))] for i in D[x]) for x,y,z in T],
                    [tuple(TL[x,min(i,z),max(i,z)] for i in D[y]) for x,y,z in S],
                    [tuple(SL[x,y,i] for i in D[z]) for x,y,z in C])
        b={}
        for w in set(W):
            z=0
            for i in bits(w):
                z|=adj[i]
                if z&valid==valid:break
            b[w]=z
        Q=[b[w] for w in W]
        for lay in layers:Q=[reduce(and_,map(Q.__getitem__,row)) for row in lay]
        V=[w&q for w,q in zip(W,Q)]
        if W==V:return 'fixed',[]
        W=V
    raise AssertionError("iteration limit")

cases={
 4:((1,2,4,8),[(0,45),(0,47),(0,63),(1,47),(1,63),(3,63),(5,45),(5,47),(5,63)]),
 5:((5,9,18),[(0,0),(0,2),(0,3),(0,6),(0,7),(4,6),(4,7),(2,5),(2,7)]),
 6:((9,18,36),[(0,0),(0,3),(0,7),(4,6),(4,7)])}
for h,(c,keys) in cases.items():
    hist=defaultdict(Counter)
    examples={}
    common={}
    for s,e in keys:
        A,ss=core(h,c,s,e)
        xs=[A] if h==4 else list(witnesses(A,h,ss))
        hist["extensions per core"][len(xs)]+=1
        for X in xs:
            n=len(X);ms,adj=geometry(X)
            for cap in ([1] if h==4 else [2,3,h]):
                for uniform in ([False] if h==4 else [False,True]):
                    valid=domain(X,h,len(c),ss,ms,adj,uniform,cap)
                    # Uniformity here uses only the NAMED hitters: each has
                    # a cyclic hit-miss-miss arm, so each is uniform on every
                    # component anti-complete to the hole. No arm is required
                    # of an unnamed hitter in these tests.
                    key=(cap,uniform)
                    if valid>>n&1:
                        hist[key,"all"]["zero"]+=1
                        continue
                    d,ws=horizons(X,adj,valid,h,len(A),range(n))
                    hist[key,"all"][d]+=1
                    if cap==(1 if h==4 else 2) and (uniform or h==4):
                        for label,v in (("hole",range(h)),("biclique",range(h,len(A))),
                                        ("hole+biclique",range(len(A)))):
                            t,w=horizons(X,adj,valid,h,len(A),v)
                            hist[key,label][t]+=1
                            if w:examples.setdefault((label,t),(s,e,w[0]))
                    if ws:
                        if key not in common:common[key]=set(ws)
                        else:common[key].intersection_update(ws)
    print("C",h,"independent path-table verification; horizon 0 means capture on turn 1")
    for k,H in hist.items():print(k,dict(H))
    print("restricted-placement examples",examples,
          "common shortest-horizon starts on individually winning boards",
          {k:sorted(v)[:4] for k,v in common.items()},flush=True)
```
