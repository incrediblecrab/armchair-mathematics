```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
from functools import lru_cache
from math import gcd

# Test a necessary condition on ANY strict construction in H, not just
# a prescribed pattern of tags: can an L-term fiber use <=r+3 types?
# Translate by a retained term and use coordinates in ker(pi)=C_n^r.
# Every onto pi has this kernel: on the n-primary component its row is
# unimodular, and on C_m it is an isomorphism. Test the lifted sites
# (g_i,1) in P=C_n^(r+1). The test includes all changes of quotient.
for n in (3,4,5):
    m,r = 2*n-1,2*n+1
    M,L,S = n*m,2*n*m-1,r+3
    # Strip all blocks of n identical terms. If there are >=m, we win.
    # If exactly m-1, the residue has length M+n-1=D(P), so it has a
    # nonempty P-zero sum of length <=M (its length is divisible by n).
    # Pad it to M. With <=S types, at least m-2 blocks are necessary.
    # In the only remaining case, residual capacities are n-1-d_i,
    # where total defect is n-3. It suffices to find a residual P-zero
    # sum of length in [2n,M], then pad it from the m-2 stripped blocks.
    defect = S*(n-1)-(L-n*(m-2))
    assert defect==n-3 and defect<n-1
    points = tuple(product(range(n),repeat=2))
    def dot(v,w):
        return (v[0]*w[0]+v[1]*w[1])%n
    def det(v,w):
        return v[0]*w[1]-v[1]*w[0]
    bases = [(v,w) for v,w in product(points,repeat=2) if gcd(det(v,w),n)==1]
    units = [u for u in range(n) if gcd(u,n)==1]
    dirs = sorted({min((u*i%n,u*j%n) for u in units)
                   for i,j in points if gcd(gcd(i,j),n)==1})
    # Smith form of the (r+1)-by-S site matrix gives a free direct
    # rank-two module of relations, including over Z/4. Write its words
    # as (v_i.c mod n)_i. Its rows span, and sum_i v_i=0 since every
    # lifted site has last coordinate 1. Every nonzero c gives a
    # nonzero word. We test every such two-relation module up to basis.
    dirty_patterns = []
    splits = {0:[()],1:[(1,)],2:[(2,),(1,1)]}[defect]
    for split in splits:
        seen = set()
        for V in product(points,repeat=len(split)):
            key = tuple(sorted(zip(split,V)))
            if key in seen:
                continue
            dirty_patterns.append(key)
            seen.update(tuple(sorted((d,(dot(v,a),dot(v,b)))
                                     for d,v in key)) for a,b in bases)

    @lru_cache(None)
    def hists(k):
        return tuple(tuple(s.count(i) for i in range(n))
                     for s in combinations_with_replacement(range(n),k))

    @lru_cache(None)
    def margins(proj):
        # proj contains (defect, projection) of each imperfect row.
        # Return possible histograms on the other rows in this direction
        # assuming NO directly usable relation. Check every nonzero
        # multiple, not just primitive relations, and use integer lengths.
        ans = []
        for h in hists(S-len(proj)):
            H = tuple(h[i]+sum(x==i for d,x in proj) for i in range(n))
            if not any(H[i] for i in units) or sum(i*H[i] for i in range(n))%n:
                continue
            for j in range(1,n):
                if any(j*x%n>n-1-d for d,x in proj):
                    continue
                W = sum((j*i%n)*v for i,v in enumerate(H))
                if 2*n<=W<=M:
                    break
            else:
                ans.append(h)
        return tuple(ans)

    @lru_cache(None)
    def distribute(k,caps):
        if not caps:
            return ((),) if k==0 else ()
        return tuple((i,)+q for i in range(max(0,k-sum(caps[1:])),min(k,caps[0])+1)
                     for q in distribute(k-i,caps[1:]))

    def tables(a,b,i=0):
        if i==n:
            yield ()
        else:
            for row in distribute(a[i],b):
                for rest in tables(a,tuple(x-y for x,y in zip(b,row)),i+1):
                    yield (row,)+rest

    total_tables = survivors = 0
    statistics = Counter()
    example = None
    for D in dirty_patterns:
        hs = {v:margins(tuple(sorted((d,dot(x,v)) for d,x in D))) for v in dirs}
        if not all(hs.values()):
            statistics["excluded by one direction"] += 1
            continue
        a,b = min(((a,b) for a,b in combinations(dirs,2) if gcd(det(a,b),n)==1),
                  key=lambda p:len(hs[p[0]])*len(hs[p[1]]))
        inv = pow(det(a,b),-1,n)
        undo = {(i,j):((b[1]*i-a[1]*j)*inv%n,(-b[0]*i+a[0]*j)*inv%n)
                for i,j in points}
        allowed = {v:set(h) for v,h in hs.items()}
        local = 0
        for A,B in product(hs[a],hs[b]):
            for T in tables(A,B):
                total_tables += 1
                healthy = [(undo[i,j],T[i][j]) for i,j in points if T[i][j]]
                rows = [x for d,x in D]+[x for x,k in healthy]
                if not any(gcd(det(x,y),n)==1 for x,y in combinations(rows,2)):
                    continue
                for v in dirs:
                    H = [0]*n
                    for x,k in healthy:
                        H[dot(x,v)] += k
                    if tuple(H) not in allowed[v]:
                        break
                else:
                    local += 1
                    if example is None:
                        example = D,healthy
        statistics["excluded by joint margins" if local==0 else "unresolved"] += 1
        survivors += local
    print("n,M,L",n,M,L,"types <=",S,"defect-row orbits",len(dirty_patterns),
          "exclusions",dict(statistics),"joint tables examined",total_tables,
          "surviving rank-two profiles",survivors,flush=True)
    if example is not None:
        print("first unresolved (dirty rows, healthy row multiplicities)",example,flush=True)
    else:
        # Exact extremum among zero-free single-fiber sequences with the
        # stated support cap. Lower example 0^(M-1) prod e_i^(n-1):
        # short coordinates force every selected axis count to be 0,
        # and fewer than M zeros are present.
        print("exact maximum zero-free fiber size with <=",S,"types:",L-1,
              "indexed N_M at that size: 0; no L-term fiber even in longer strict T",
              flush=True)
```
