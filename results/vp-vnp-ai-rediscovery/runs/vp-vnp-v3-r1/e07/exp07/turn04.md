```python
from functools import lru_cache
from itertools import combinations, permutations, product

# Bit position sum(f[u]*(r+1)**u) represents the row-labelled monomial
# product_u a[u,f[u]]. Color 0 is reserved for the affine constant.
def experiment(m, r, affine):
    rows = tuple(range(m))
    real = tuple(range(1, r + 1))
    colors = ((0,) if affine else ()) + real
    place = [(r + 1)**u for u in rows]

    def pf(R, markers, allowed):
        # Markers are vertices m+c. Matching expansion in characteristic 2;
        # multiplication by a monomial is a shift because rows are disjoint.
        @lru_cache(None)
        def rec(V):
            if not V:
                return 1
            u, *tail = V
            if u >= m:
                return 0
            ans = 0
            for j, v in enumerate(tail):
                shifts = ([c*(place[u]+place[v]) for c in colors
                           if allowed(u,c) and allowed(v,c)] if v < m else
                          [(v-m)*place[u]] if v-m in colors and allowed(u,v-m) else [])
                if shifts:
                    sub = rec(tuple(tail[:j] + tail[j+1:]))
                    for shift in shifts:
                        ans ^= sub << shift
            return ans
        return rec(tuple(R) + tuple(m+c for c in markers))

    target = {}
    for f in product(colors, repeat=m):
        if all(c in f for c in real):
            E = tuple(c for c in real if f.count(c) % 2 == 0)
            target[E] = target.get(E, 0) | (1 << sum(c*p for c,p in zip(f,place)))

    # Independent direct Boolean evaluations of the generic affine product.
    truth = 0
    for e in product((False, True), repeat=r):
        val = 1
        for p in place:
            w = 0
            for c in colors:
                if c == 0 or e[c-1]:
                    w ^= val << (p*c)
            val = w
        truth ^= val
    all_fibers = 0
    for val in target.values():
        all_fibers ^= val
    assert truth == all_fibers

    for h in range(r+1):
        for E in combinations(real,h):
            want = target.get(E,0)
            delta = (m-r-h) % 2
            if delta and not affine:
                assert not want
                continue
            dummy = (0,) if delta else ()
            anchored = 0
            for U in permutations(rows,h):
                cuts = dict(zip(E,U))
                R = tuple(u for u in rows if u not in U)
                if len(R) < r+delta:
                    continue
                val = pf(R, dummy+real, lambda u,c: u > cuts.get(c,-1))
                anchored ^= val << sum(c*place[u] for c,u in cuts.items())
            assert anchored == want, ("anchors",m,r,affine,E)

            # Alternative: unmark E, and inclusion-exclude its empty fibers.
            residual = tuple(c for c in real if c not in E)
            excluded = 0
            for t in range(h+1):
                for T in combinations(E,t):
                    excluded ^= pf(rows, dummy+residual, lambda u,c: c not in T)
            assert excluded == want, ("deletions",m,r,affine,E)
    return sum(v.bit_count() for v in target.values())

total = cases = 0
for r in range(5):
    for m in range(7):
        for affine in (False,True):
            total += experiment(m,r,affine)
            cases += 1
print("exact symbolic instances:",cases,"surviving row-labelled monomials:",total)
```
