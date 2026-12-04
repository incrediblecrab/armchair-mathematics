```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from functools import lru_cache
from importlib.util import find_spec
from ctypes.util import find_library

# Cutoff-free necessary test for amplification in the HOOK factor.
# Write d=tau-rho. Keep the union of the rows touched by the three d's.
# A deleted empty row separates the skew diagrams above and below it.
# For adjacent retained rows, gaps >= max_j d^j_i are indistinguishable,
# both at base and in the central tripled skew diagram.
def deficits(n):
    ans = []
    for cells in combinations_with_replacement(range(n), 3):
        d = [0]*n
        for i in cells:
            d[i] += 1
        ans.append(tuple(d))
    return ans

@lru_cache(maxsize=150000)
def hook(d, g, m):
    # g contains actual gaps at this scale. Count the two Pieri chains
    # (2m,m) minus (2m+1,m-1), parameterizing the second strip row by row.
    f = [1] + [0]*m
    for i, di in enumerate(d):
        lo = max(0, d[i-1]-g[i-1]) if i else 0
        hi = min(di, g[i]) if i < len(g) else di
        if lo > hi:
            return 0
        f = [sum(f[s-j] for j in range(lo, min(s, hi)+1)) for s in range(m+1)]
    return f[m]-f[m-1]

def collinear(a,b,c):
    u = [x-y for x,y in zip(b,a)]
    v = [x-y for x,y in zip(c,a)]
    j = next(i for i,x in enumerate(u) if x)
    return all(u[j]*y == v[j]*x for x,y in zip(u,v))

def subset_sums(d):
    ans = [0]
    for v in d:
        ans += [x+v for x in ans]
    return ans

stats = Counter()
examples = []
for n in range(2,9):
    D = deficits(n)
    ss = {d:subset_sums(d) for d in D}
    masks = {d:sum(1<<i for i,x in enumerate(d) if x) for d in D}
    here = Counter()
    for a,b,c in combinations(D,3):
        if masks[a] | masks[b] | masks[c] != (1<<n)-1 or collinear(a,b,c):
            continue
        labs = (a,b,c)
        mx = tuple(map(max,zip(*labs)))
        mn = tuple(map(min,zip(*labs)))
        center = tuple(map(sum,zip(*labs)))
        ranges = [range(max(0, *(d[i]-d[i+1] for d in labs)), mx[i]+1)
                  for i in range(n-1)]
        forced = None
        for g in product(*ranges):
            here["gap_profiles"] += 1
            if any(hook(d,g,1) != 1 for d in labs):
                continue
            here["three_unit_tails"] += 1
            h = hook(center, tuple(3*x for x in g), 3)
            assert h >= 1
            if h == 1:
                continue
            here["amplified_before_base_filter"] += 1
            if forced is None:
                # The LR support for fixed A,B is given by Horn upper bounds
                # on subset sums of rho, dominance, and size. Thus any other
                # partition tau-d whose every subset sum of d lies between
                # the three extrema MUST also occur in A*B (saturation).
                # Untouched original rows contribute zero to all deficit sums.
                lower = tuple(map(min,zip(ss[a],ss[b],ss[c])))
                forced = []
                for d in D:
                    if d in labs or not all(l <= v <= u for l,v,u in zip(mn,d,mx)):
                        continue
                    if all(v >= l for v,l in zip(ss[d],lower)):
                        forced.append(d)
            # If a clipped gap corresponds to deleted rows, d[i]<=mx[i]
            # guarantees that reinserting them still gives a partition.
            if any(all(d[i]-d[i+1] <= x for i,x in enumerate(g)) and hook(d,g,1)>0
                   for d in forced):
                here["forced_fourth_base_channel"] += 1
                continue
            here["unresolved_profiles"] += 1
            if len(examples)<6:
                examples.append((n,labs,g,h))
    stats.update(here)
    print("active rows",n, dict(here),flush=True)

print("TOTAL",dict(stats),"unresolved examples (deficits, clipped gaps, central hook)",examples)
print("available exact backends",
      {p:bool(find_spec(p)) for p in ("z3","islpy","ppl","PyNormaliz")},
      {p:find_library(p) for p in ("z3","isl","ppl","normaliz")})
```
