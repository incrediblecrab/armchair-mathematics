```python
from functools import lru_cache
from itertools import combinations, permutations
from math import comb, factorial, gcd, prod

# F is q=m-k+1 vertex-disjoint K_{1,k-1}'s, padded only if s would be <4.
# Use the q centers and the first star's k-1 leaves as a Vandermonde basis.
def experiment(k, m, exhaustive):
    q = m-k+1
    n = max(k*q, m+4)
    s = n-m
    C = frozenset(range(q))
    L = [tuple(range(q+i*(k-1), q+(i+1)*(k-1))) for i in range(q)]
    E = tuple((i,b) for i in range(q) for b in L[i])
    D = len(E)
    coords = tuple(combinations(range(m), 2))
    @lru_cache(None)
    def value(T, e):
        a,b = e
        return (b-a)*prod((a-t)*(b-t) for t in T)
    def primitive(v):
        g = gcd(*v)
        return tuple(x//g for x in v) if g else tuple(v)
    def insert(B,v):
        v = primitive(v)
        for i,w in sorted(B.items()):
            if v[i]:
                a,b = w[i],v[i]
                v = primitive([a*x-b*y for x,y in zip(v,w)])
        p = next((i for i,x in enumerate(v) if x),None)
        if p is not None:
            B[p] = v

    # In ANY repair, O must hit every unmarked star: a full star has
    # F-degree k-1, above the allowed path-chord maximum k-2. There is
    # exactly one outsider per unmarked star. Deleting a leaf instead of
    # its center would leave two disjoint supports of size k-1 > k/2.
    # Hence O consists precisely of the unmarked centers. In the repaired
    # copy the marked center u must be a path endpoint: its k-2 remaining
    # leaves are compulsory path vertices, all nonadjacent to u in G.
    # Only the first path-edge clique contains u. All other clique rows
    # vanish on the mark and have outside sets containing every center.
    upper = comb(m-q,2)
    B = {}
    u,v = E[0]
    for a,b in combinations(L[u],2):
        # Put v first among the leaves and make a,b consecutive.
        rest = [t for t in L[u] if t not in (v,a,b)]
        leaves = ([v,b if v==a else a]+rest) if v in (a,b) else [v,a,b]+rest
        p = [u]+leaves
        assert set(p)=={u,*L[u]} and abs(p.index(a)-p.index(b))==1
        T = frozenset(C | (set(L[u])-{a,b}))
        w = tuple(value(T,e) for e in coords)
        assert value(T,(u,v))==0 and [e for e,x in zip(coords,w) if x]==[(a,b)]
        insert(B,w)
    assert len(B)==upper

    if exhaustive:
        # Independent check: enumerate outsider sets, live complement
        # edges, padded path supports and every valid path up to reversal.
        @lru_cache(None)
        def orders(bad):
            return tuple(p for p in permutations(range(k)) if p[0]<p[-1] and
                         all(tuple(sorted(ab)) not in bad for ab in zip(p,p[1:])))
        def paths(live):
            support = tuple(sorted(set(x for e in live for x in e)))
            if len(support)>k:
                return support, ()
            idx = {x:i for i,x in enumerate(support)}
            return support,orders(frozenset((idx[a],idx[b]) for a,b in live))
        reached, kernels = set(),set()
        count = 0
        for O in combinations(range(n),m-k):
            O = frozenset(O)
            live = frozenset(e for e in E if O.isdisjoint(e))
            support,ps = paths(live)
            assert not ps, ("unrepaired target",O)
            if len(support)>k+2:
                continue
            for mark in live:
                S,ps = paths(live-{mark})
                if not ps:
                    continue
                reached.add(mark)
                assert O==C-{mark[0]}
                choices = sorted(set(range(n))-O-set(S))
                for pad in combinations(choices,k-len(S)):
                    labels = S+pad
                    for ix in ps:
                        count += 1
                        p = tuple(labels[i] for i in ix)
                        ts = [(O|set(p))-{a,b} for a,b in zip(p,p[1:])]
                        assert sum(bool(value(t,mark)) for t in ts)==1
                        for t in ts:
                            assert all(value(t,e)==0 for e in E if e!=mark)
                            if value(t,mark)==0:
                                assert C<=t
                                kernels.add(t)
        direct = {}
        for T in kernels:
            insert(direct,[value(T,e) for e in coords])
        assert reached==set(E) and len(direct)==len(B)
        assert count==D*(s+1)*factorial(k-2)
    else:
        count = None

    sat = (m//2 if k==3 else (m//2 if m%2==0 else (m+3)//2) if k==4
           else (5*m-4+5)//6 if k==5 else
           m-m//((3*2**(k//2-1)-2) if k%2==0 else (2**((k+1)//2)-2)))
    print((s,k,m), "D",D,"r",len(B),"sat_path",sat,
          "rank_shortfall",sat-len(B),"actual_D_slack",comb(m,2)-sat-D,
          "placements_direct",count,flush=True)

for k,m in [(3,4),(3,5),(3,6),(4,5),(4,6),(5,7),(6,10)]:
    experiment(k,m,True)
for k,m in [(3,30),(4,31),(5,30),(6,12),(7,17),(8,23),(9,30),(10,46)]:
    experiment(k,m,False)
```
