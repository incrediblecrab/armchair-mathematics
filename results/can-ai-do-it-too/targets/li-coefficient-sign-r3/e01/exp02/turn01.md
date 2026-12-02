```python
from collections import Counter
from functools import cache
from itertools import accumulate

def partitions(n, least=1):
    if n == 0:
        yield ()
        return
    for d in range(least, n // 2 + 1):
        for rest in partitions(n - d, d):
            yield (d,) + rest
    if n >= least:
        yield (n,)

def weights(a, b, i=0, j=0):
    return (1,) * (2*b) + (3-i, 2-j) + (1,) * (2*a)

def ordering_test(w):
    boundaries = set(accumulate(w))

    @cache
    def feasible(parts):
        if not parts:
            return True
        if sum(parts) not in boundaries:
            return False
        return any(feasible(parts[:r] + parts[r+1:])
                   for r, d in enumerate(parts)
                   if r == 0 or d != parts[r-1])
    return feasible

def coverage(a, b, types):
    tests = [(i+j, ordering_test(weights(a, b, i, j)))
             for i in range(3) for j in range(2)]
    missing = 0
    shortest = None
    covered_by_ones = Counter()
    for parts in types:
        ones = parts.count(1)
        if any(s <= ones and test(parts[s:]) for s, test in tests):
            covered_by_ones[min(2, ones)] += 1
        else:
            missing += 1
            if shortest is None or (len(parts), parts) < (len(shortest), shortest):
                shortest = parts
    for _, test in tests:
        test.cache_clear()
    return missing, shortest, tuple(covered_by_ones[q] for q in range(3))

def cut_sum(a, b):
    # A detached extra leaf would be a singleton, so only spine cuts contribute.
    p = (0,) + tuple(accumulate(weights(a, b)))
    k = (p[-1] - 3) // 2
    dp = [Counter() for _ in p]
    dp[0][0, 0] = 1
    for start in range(len(p)-1):
        for end in range(start+1, len(p)):
            size = p[end] - p[start]
            if size == 1:
                continue
            for (blocks, odd), multiplicity in dp[start].items():
                if size % 2 and odd:
                    continue
                new_odd = size if size % 2 else odd
                dp[end][blocks+1, new_odd] += multiplicity
    H = [0] * (k+1)
    for (blocks, odd), multiplicity in dp[-1].items():
        if odd:
            H[blocks-1] += odd * multiplicity
    coefficient = sum((-1)**(k-f) * (1 << f) * h for f, h in enumerate(H))
    return coefficient, dp[-1][k+1, 3], H

survivors = []
for s in range(9, 16):
    n = 2*s + 5
    types = tuple(partitions(n))
    for b in range((s-1)//2, 0, -1):
        a = s-b
        missing, obstruction, bins = coverage(a, b, types)
        c, triple_count, H = cut_sum(a, b)
        print(f"(a,b)=({a},{b}) n={n} covered={len(types)-missing}/{len(types)}"
              f" shortest_missing={obstruction} coefficient={c} triple_count={triple_count}",
              flush=True)
        if not missing:
            survivors.append((a, b, c))
            print("  covered by number of ones (0,1,2+):", bins,
                  " H_f=sum of odd component sizes over contributing f-edge cuts:", H,
                  flush=True)
print("CPET survivors (a,b,coefficient):", survivors)
```
