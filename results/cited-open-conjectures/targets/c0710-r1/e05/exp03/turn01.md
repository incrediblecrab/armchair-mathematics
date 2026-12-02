```python
from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict
from itertools import combinations
from math import gcd, isqrt, prod

N, m, H = 57, 13, 5
L = N - 1

def square(t):
    return t >= 0 and isqrt(t)**2 == t

benchmark = [i for i in range(N) if square(1 + 24*i)]
assert len(benchmark) == m - 1 and square(1 + 24*N)
assert sum(range(1, H + 1)) + (m - 1 - H)*(H + 1) > L

def search(odd_primes):
    q = 8 * prod(odd_primes)
    stats = Counter()
    best = 0
    for h in range(1, H + 1):
        # z^2-x^2=hq gives A=(z-x)/2, B=(z+x)/2, AB=hq/4.
        M = h*q//4
        t, divisors = M, [1]
        for p in (2, *sorted(set(odd_primes) | {3, 5})):
            old = divisors[:]
            power = 1
            while t % p == 0:
                t //= p
                power *= p
                divisors.extend(d*power for d in old)
        assert t == 1
        groups = defaultdict(list)
        for A in divisors:
            if A*A >= M:
                continue
            x = M//A - A
            if gcd(x, q) == 1:
                s = x*x
                groups[s % q].append(s)
                stats["unit_gap_pairs"] += 1
        for starts in groups.values():
            starts.sort()
            for i, s in enumerate(starts):
                for v in starts[i+1:]:
                    k = (v - s)//q
                    if k + h > L:
                        break
                    stats["joins"] += 1
                    lo = k + h - L
                    # Union of windows with starts j=lo,...,0 relative to s.
                    hits = [d for d in range(lo, L+1) if square(s + d*q)]
                    for j in range(lo, 1):
                        stats["windows_with_multiplicity"] += 1
                        count = bisect_right(hits, j+L) - bisect_left(hits, j)
                        best = max(best, count)
                        if count >= m:
                            a = s + j*q
                            indices = [n for n in range(N) if square(a+n*q)]
                            assert len(indices) == count > len(benchmark)
                            print("WIN", (N, q, a), "indices", indices,
                                  "benchmark_indices", benchmark, flush=True)
                            raise SystemExit
    return stats, best

assert search((3,))[1] == 12  # Known control: step 24.
primes = [p for p in range(17, 98)
          if all(p % d for d in range(2, isqrt(p)+1))]
totals, maxima = Counter(), Counter()
steps = []
for triple in combinations(primes, 3):
    odd = (3, 5, 7, 11, 13, *triple)
    steps.append(8 * prod(odd))
    stats, best = search(odd)
    totals.update(stats)
    maxima[best] += 1

assert len(set(steps)) == 969
print("N", N, "target", m, "benchmark", len(benchmark),
      "steps", len(steps), "q_range", (min(steps), max(steps)))
print("totals", dict(totals))
print("steps_by_maximum_in_joined_windows (0=no join)", sorted(maxima.items()))
```
