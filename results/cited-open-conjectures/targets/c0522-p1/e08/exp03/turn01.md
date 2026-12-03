```python
from itertools import combinations_with_replacement, permutations
from collections import Counter
from functools import cache
from math import comb, factorial, prod

def rectangles(h, w, k):
    n = h*w
    r = n-2*k
    full = (1 << n)-1
    cells = range(n)
    adj = [sum(1 << y for y in cells if x//w != y//w and x%w != y%w)
           for x in cells]
    assert len({a.bit_count() for a in adj}) == 1
    delta = adj[0].bit_count()
    masks = range(1 << h)
    weights = [x.bit_count() for x in masks]
    row_actions = [[sum(1 << pi[i] for i in range(h) if m >> i & 1)
                    for m in masks] for pi in permutations(range(h))]
    seen = set()
    orbits = labeled = bad_orbits = bad_labeled = 0
    best = witness = failure = None

    for columns in combinations_with_replacement(masks, w):
        if sum(map(weights.__getitem__, columns)) != r or columns in seen:
            continue
        images = {tuple(sorted(map(action.__getitem__, columns))) for action in row_actions}
        seen.update(images)
        mult = len(images) * factorial(w) // prod(factorial(v) for v in Counter(columns).values())
        orbits += 1
        labeled += mult
        F = sum(1 << (i*w+j) for j,m in enumerate(columns) for i in range(h) if m >> i & 1)

        @cache
        def p(S):
            if not S:
                return 1
            x = S & -S
            T = S ^ x
            partners = T & adj[x.bit_length()-1]
            total = 0
            while partners:
                y = partners & -partners
                partners ^= y
                total += p(T ^ y)
            return total

        inside, outside = p(F), p(full ^ F)
        if outside and not inside:
            bad_orbits += 1
            bad_labeled += mult
            if failure is None:
                failure = (columns, inside, outside)
        if h != 3 and inside and outside:
            for x in cells:
                if not F >> x & 1:
                    continue
                partners = F & adj[x] & ~((1 << (x+1))-1)
                while partners:
                    y = partners & -partners
                    partners ^= y
                    using = p(F ^ (1 << x) ^ y)
                    if using and (best is None or inside-using < best):
                        best = inside-using
                        witness = (columns, divmod(x,w), divmod(y.bit_length()-1,w),
                                   inside, using, outside)
        p.cache_clear()
    assert labeled == comb(n,r)
    print(f"K({h},{w}) k={k} delta={delta}: orbits={orbits} labeled={labeled}",
          f"closure_failures(orbits,labeled)={(bad_orbits,bad_labeled)}",
          f"first_failure(columns,pF,pExt)={failure}",
          f"min_avoiding={best} argmin(columns,a,b,pF,pRest,pExt)={witness}", flush=True)

for args in [(3,8,6),(4,6,6),(5,6,8)]:
    rectangles(*args)
```
