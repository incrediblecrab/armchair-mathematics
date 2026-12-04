```python
from math import comb
from functools import lru_cache

K = {0,1,2,6,8,14,15,29,42,44,45,51,52}
seeds = {44:(0,2,15,29,42,44), 52:(0,1,8,44,51,52)}

def mask(S):
    return sum(1 << i for i in S)

def choose(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def apply(N):
    r = N-51
    left = (1 << r)-1
    right = left << (N-r)
    mid = ((1 << N)-1) ^ (left | right)

    @lru_cache(None)
    def completions(l,m,h):
        # Complete a forced union to 13 hits, with >=2 in each end block.
        return sum(choose(r-l,i)*choose(r-h,j)*choose(N-2*r-m,13-l-m-h-i-j)
                   for i in range(max(0,2-l),r-l+1)
                   for j in range(max(0,2-h),r-h+1))

    translates = {s:[mask(S) << j for j in range(N-max(S))]
                  for s,S in seeds.items()}

    def avoid(F):
        # Inclusion-exclusion, discarding unions too large to fit in 13 hits.
        unions = {0:1}
        for f in F:
            step = unions.copy()
            for u,coef in unions.items():
                v = u | f
                if v.bit_count() <= 13:
                    step[v] = step.get(v,0)-coef
                    if not step[v]:
                        del step[v]
            unions = step
        return sum(coef*completions((u&left).bit_count(),(u&mid).bit_count(),
                                    (u&right).bit_count()) for u,coef in unions.items())

    total = avoid([])
    if N == 53:
        assert total == comb(49,9)
        assert all(any(f & mask(K) == f for f in V) for V in translates.values())
    a,b = (total-avoid(translates[s]) for s in (44,52))
    survive = avoid(translates[44]+translates[52])
    both = a+b-(total-survive)
    assert 0 <= both <= min(a,b) and 0 < survive < total
    print(N, total, a, b, both, total-survive, survive)

print("N | endpoint-eligible 13-subsets | excluded by 44 | by 52 | by both | by either | remaining")
for N in range(53,58):
    apply(N)
```
