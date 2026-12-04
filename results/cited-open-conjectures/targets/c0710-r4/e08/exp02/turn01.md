```python
from bisect import bisect_right
from collections import Counter
from math import gcd, isqrt, prod
from sympy import nextprime, primerange

def hits(a, q):
    out = []
    for i in range(55):
        n = a + i*q
        r = isqrt(n)
        if r*r == n:
            out.append(i)
    return tuple(out)

benchmark = hits(1, 24)
print("benchmark N=55:", benchmark, "count:", len(benchmark))

# All distinct windows for integer 0 <= T <= 50000, plus higher thresholds.
primes = list(primerange(2, 51000))
windows = [(0 if j == 0 else primes[j-1], primes[j:j+15])
           for j in range(bisect_right(primes, 50000) + 1)]
for T in (10**5, 10**6, 10**9, 10**12, 10**18):
    p, P = T, []
    for _ in range(15):
        p = int(nextprime(p))
        P.append(p)
    windows.append((T, P))

masks = [tuple(j for j in range(15) if ((j+1) & v).bit_count() % 2)
         for v in range(1, 16)]
assert all(len(m) == 8 for m in masks)
assert all(len(set(m)^set(n)) == 8 for j,m in enumerate(masks) for n in masks[:j])

stats, anchor_stats = {}, Counter()
best, tall_example, uncovered = None, None, []
for T, P in windows:
    total = prod(P)
    lo8, hi8, hi7 = prod(P[:8]), prod(P[-8:]), prod(P[-7:])
    # Sufficient inequalities for an all-labelings obstruction, tracked
    # independently of the direct square counts.
    uniform = (P[0] > 3 and 162*hi7 < 2*lo8
               and 2*(4*lo8-81*hi7) > 6*hi8
               and 2*(4*hi8+81*hi7) < 10*lo8)
    if not uniform:
        uncovered.append(T)
    group = "T<1000" if T < 1000 else "1000..50000" if T <= 50000 else "high samples"
    hist = stats.setdefault(group, Counter())
    for v, mask in enumerate(masks, 1):
        D = prod(P[j] for j in mask)
        E, q = total//D, 24*total
        x, y = 4*D-81*E, 4*D+81*E
        a = x*x
        assert y*y-a == 54*q
        H = hits(a, q)
        assert H[0] == 0 and H[-1] == 54
        hist[len(H)] += 1
        left, right = bool({1,2}.intersection(H)), bool({52,53}.intersection(H))
        anchor_stats[left, right] += 1
        case = (T, v, D, E, a, q, H)
        if best is None or len(H) > len(best[-1]):
            best = case
        if tall_example is None and x > 0 and y*y > (1 << 256)*gcd(a,q):
            tall_example = case

print("distinct windows:", len(windows))
for group, hist in stats.items():
    print(group, "hit-count histogram:", sorted(hist.items()))
print("anchor (left,right) histogram:", sorted(anchor_stats.items()))
print("best (T,v,D,E,a,q,indices):", best)
print("first example beyond normalized height 2^256:", tall_example)
print("windows failing sufficient inequalities:", len(uncovered),
      "first/last T:", (uncovered[0], uncovered[-1]) if uncovered else None)
```
