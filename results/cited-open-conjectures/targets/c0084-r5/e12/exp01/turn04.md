```python
from itertools import permutations, combinations
from collections import Counter, defaultdict

def local_certificate(blocks):
    n = sum(blocks)
    ends, k = [], 0
    for b in blocks:
        ends.append(tuple(range(k+1, k+b+1)))
        k += b
    W = [p for p in permutations(range(1,n+1))
         if all(set(p[B[0]-1:B[-1]]) == set(B) for B in ends)]
    idx = {p:i for i,p in enumerate(W)}
    T = [r for B in ends for r in combinations(B,2)]
    def inv(p): return sum(a>b for a,b in combinations(p,2))
    def left(p,r):
        a,b = r
        return tuple({a:b,b:a}.get(v,v) for v in p)
    N = [{r:idx[left(p,r)] for r in T} for p in W]
    L = list(map(inv,W))
    # Generate intrinsic principal ideals directly from all downward reflection edges.
    D = [1<<i for i in range(len(W))]
    for i in sorted(range(len(W)),key=L.__getitem__):
        for v in N[i].values():
            if L[v]<L[i]: D[i] |= D[v]
    def contains(I,i): return (I>>i)&1
    def size(I,i,labels): return sum(contains(I,N[i][r]) for r in labels)
    def maximal(I):
        return [i for i in range(len(W)) if contains(I,i)
                and not any(i!=m and contains(I,m) and contains(D[m],i) for m in range(len(W)))]
    planes = {t:set() for t in T}
    for t,r in permutations(T,2):
        Q = set(t)|set(r)
        plane = (t,r) if len(Q)==4 else tuple(s for s in T if set(s)<=Q)
        planes[t].add(tuple(sorted(plane)))
    cases = defaultdict(Counter)
    active = Counter()
    exceptions = Counter()
    for j in range(n-1):
        if (j+1,j+2) not in T: continue
        masks = {0}
        for m,p in enumerate(W):
            if p[j]>p[j+1]: masks |= {I|D[m] for I in masks}
        for I in sorted(masks):
            d = [size(I,i,T) for i in range(len(W))]
            maxima = maximal(I)
            for u,p in enumerate(W):
                if not contains(I,u) or p[j]<p[j+1]: continue
                through = [m for m in maxima if contains(D[m],u)]
                pure = all(L[m]==d[u] for m in through)
                rank2 = all(size(I,v,F)>=size(I,u,F)
                            for t,v in N[u].items() if contains(I,v) for F in planes[t])
                total = all(d[v]>=d[u] for v in N[u].values() if contains(I,v))
                for t,v in N[u].items():
                    if not contains(I,v) or L[v]<=L[u] or W[v][j]>W[v][j+1]: continue
                    beta = W[v][j:j+2]
                    z = N[u][beta]
                    P = set(t)|set(beta)
                    orbit = [idx[tuple(dict(zip(sorted(P),b)).get(a,a) for a in p)]
                             for b in permutations(sorted(P))]
                    assert len(P)==3 and len(set(orbit))==6 and all(contains(I,i) for i in orbit)
                    assert L[z]>L[u] and W[z][j]>W[z][j+1]
                    gain, change = d[v]-d[u], d[z]-d[v]
                    for name,ok in (("all",True),("pure",pure),("rank2",rank2),
                                    ("total",total),("pure+total",pure and total),
                                    ("pure+rank2",pure and rank2)):
                        if ok: cases[name][gain,change]+=1
                    if pure and rank2 and gain>0:
                        active[(j+1,hex(I),p,t,beta,(d[u],d[v],d[z]))]+=1
                    if change<0:
                        exceptions[(pure,rank2,total)]+=1
    print("blocks",blocks,"counts by (d(y)-d(x), d(y')-d(y))")
    for f in ("all","total","pure","rank2","pure+total","pure+rank2"):
        print(f,sorted(cases[f].items()))
    print("decreasing by (purity, rank-two nondecrease, total nondecrease)",sorted(exceptions.items()))
    print("locally positive exchanges satisfying purity and rank-two nondecrease (j,mask,u,lambda,beta,degrees):")
    for rec,v in sorted(active.items()): print(rec,v)

local_certificate((4,))
local_certificate((3,2))
```
