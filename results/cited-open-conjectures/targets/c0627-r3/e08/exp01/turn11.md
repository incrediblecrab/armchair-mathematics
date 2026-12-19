```python
from itertools import combinations_with_replacement, permutations
from functools import lru_cache
from collections import Counter
from math import comb

# Remaining low-rank lift cases: B comprises m distinct divided labels
# of affine rank d=3 or 4. Slice the n=46-2m distinct leftovers O by
# H=span(B-B). The 2^c column sizes (c=6-d) are the only input below.
# Seek c parallel-pair gadgets with independent directions modulo H,
# while preserving an affine frame of O for the ordinary parity choices.

def experiment(d):
    c = 6-d
    N, cap = 1 << c, 1 << d
    edges = {v: [(x,x^v) for x in range(N) if x < (x^v)]
             for v in range(1,N)}

    def extend(span, x):
        return span | sum(1 << (i^x) for i in range(N) if span >> i & 1)

    @lru_cache(maxsize=180000)
    def gadgets(p, span):
        if span == (1 << N)-1:
            return True
        options = []
        for v, es in edges.items():
            if span >> v & 1:
                continue
            active = sorted(((p[x]*p[y],x,y) for x,y in es if p[x]*p[y]),
                            reverse=True)
            total = sum(z[0] for z in active)
            if total > cap:
                options.append((total,v,active))
        if span.bit_count() == N//2:
            return bool(options)
        for _,v,active in sorted(options, reverse=True):
            sp = extend(span,v)
            # Within this quotient direction there are only 2^d actual
            # differences. Restrict to a subset of column edges with
            # >2^d crossings. Whichever collision occurs, the two pairs
            # are index-disjoint (the parity sites are distinct).
            for size in range(1,len(active)+1):
                from itertools import combinations
                worked = False
                for es in combinations(active,size):
                    if sum(e[0] for e in es) <= cap:
                        continue
                    good = True
                    for i,(_,x,y) in enumerate(es):
                        for _,u,w in es[i:]:
                            if x == u and min(p[x],p[y]) < 2:
                                continue
                            q = list(p)
                            for a in (x,y,u,w):
                                q[a] -= 1
                            if not gadgets(tuple(q),sp):
                                good = False
                                break
                        if not good:
                            break
                    if good:
                        worked = True
                        break
                if worked:
                    return True
        return False

    def certify(p, order):
        # Extend a frame successively through the columns in this order.
        # h is the dimension of its direction space intersected with H.
        # A k-site column needs at least ceil(log2 k) inner dimensions.
        # Test EVERY possible frame charge, not just a favorable frame.
        cols = [x for x in order if p[x]]
        origin = cols[0]
        def step(i,h,span,left):
            if i == len(cols):
                return gadgets(tuple(left),1)
            x = cols[i]
            k = p[x]
            delta = x ^ origin
            inc = int(i == 0 or not (span >> delta & 1))
            sp = extend(span,delta)
            for hh in range(max(h,(k-1).bit_length()), min(d,h+k-inc)+1):
                left[x] = k-inc-(hh-h)
                if not step(i+1,hh,sp,left):
                    left[x] = k
                    return False
            left[x] = k
            return True
        return step(0,0,1,list(p))

    geom = [(0,1,2,3)] if c == 2 else [
        (0,1,2)+a for a in permutations(range(3,8))
        if next(x for x in a if x != 3) == 4]
    cuts = [tuple(x for x in range(N) if (x&v).bit_count()%2)
            for v in range(1,N)]
    for m in range(7,12):
        if m > cap:
            continue
        n = 46-2*m
        s = min(d,(m-1)//2)
        t = 6-s
        assert t >= c and m >= 2*s+1 and n-4*t >= 13
        # After c projected-independent gadgets, the quotient of B by
        # their actual directions has rank d. Grow to t independent
        # directions. B's projection then still spans the entire
        # s-dimensional quotient. Use s independent whole-pair switches.
        for j in range(c,t):
            a = n-7-4*j
            q,r = divmod(a,1<<j)
            assert comb(a,2)-q*comb(1<<j,2)-comb(r,2) > 64-(1<<j)

        stats = Counter()
        miss = Counter()
        first = {}
        for asc in combinations_with_replacement(range(cap+1),N):
            if sum(asc) != n:
                continue
            seen = set()
            for g in geom:
                p = [0]*N
                for x,k in zip(g,reversed(asc)):
                    p[x] = k
                p = tuple(p)
                if p in seen:
                    continue
                seen.add(p)
                a = min(min(b,n-b) for C in cuts for b in [sum(p[x] for x in C)])
                if a < 3:
                    stats["thin"] += 1
                    continue
                orders = [g]
                # Alternative orders are sound: each separately tests
                # all frame charges in its own order.
                orders += [g[i:]+g[:i] for i in range(1,N)]
                if any(certify(p,order) for order in orders):
                    stats["certified"] += 1
                else:
                    stats["thick unresolved"] += 1
                    miss[a] += 1
                    first.setdefault(a,p)
        print("m,d,n,s,t", (m,d,n,s,t), "column tables",dict(stats),
              "unresolved by minimum cut",sorted(miss.items()),
              "first unresolved per cut",first,flush=True)
    gadgets.cache_clear()

experiment(4)
experiment(3)
```
