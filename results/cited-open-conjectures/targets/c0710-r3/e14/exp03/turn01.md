```python
from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt
from collections import Counter

def square(x):
    return x >= 0 and isqrt(x)**2 == x

N = 70
benchmark = [n for n in range(N) if square(1 + 24*n)]
print("benchmark indices:", benchmark)
assert len(benchmark) == 13

divs = {g: [h for h in range(1, 2*g + 1) if (2*g) % h == 0]
        for g in range(1, 18)}
products = {(g, h): {x*y for x in divs[g] for y in divs[h]}
            for g in divs for h in divs}
stats = Counter()
seeds = {}
control = None

for i, j, k in combinations(range(1, 18), 3):
    stats["blocks"] += 1
    ratios = set()
    for u in products[i, k-j]:
        for v in products[j, k-i]:
            if u < v:
                g = gcd(u, v)
                ratios.add((u//g, v//g))
    stats["distinct (block,c)"] += len(ratios)
    for p, r in ratios:
        # For c=p/r the equation is A*T^2 - 2*H*T + C = 0.
        A = k*p*p + (r-p)*p*i
        H = k*r*p
        C = k*r*r - (r-p)*r*j
        delta = H*H - A*C
        if not square(delta):
            continue
        d = isqrt(delta)
        for tnum in {H-d, H+d}:
            stats["rational roots"] += 1
            T = F(tnum, A)
            if not (T > 1 and j > i*T and i*T*T > j):
                continue
            z = (i*T*T-j) / (2*(j-i*T))
            slope = (2*z+1) / (i*z*z)
            L, D = slope.as_integer_ratio()
            assert all(square(D*D + n*L*D) for n in (0, i, j, k))
            stats["admissible (block,c,T)"] += 1
            stats["placements before deduplication"] += N-k
            if (i, j, k, p, r, T) == (2, 5, 7, 1, 5, F(5, 3)):
                control = (str(z), L, D)
            # All windows end at or after k. For equal slopes, the least
            # k gives the union of the start ranges [k-69, 0].
            witness = (k, i, j, p, r, T)
            if (L, D) not in seeds or witness < seeds[L, D]:
                seeds[L, D] = witness

assert control == ("1/6", 24, 1)
print("control (z,L,D):", control)
print("enumeration:", dict(stats), "distinct slopes:", len(seeds))

window_hist = Counter()
slope_max_hist = Counter()
tie_offsets = set()
other_ties = 0
other_example = None
best = -1
best_key = None
best_example = None

for (L, D), (k, i, j, p, r, T) in seeds.items():
    q = L*D
    lo = k-(N-1)
    hit = [square(D*D + n*q) for n in range(lo, N)]
    prefix = [0]
    for b in hit:
        prefix.append(prefix[-1] + b)
    local_max = 0
    for s in range(lo, 1):
        m = prefix[s-lo+N] - prefix[s-lo]
        window_hist[m] += 1
        local_max = max(local_max, m)
        a = D*D+s*q
        key = (q, abs(a), a)
        if m > best or (m == best and key < best_key):
            indices = [n for n in range(N) if square(a+n*q)]
            assert len(indices) == m
            best, best_key = m, key
            best_example = dict(q=q, a=a, indices=indices,
                                roots=[isqrt(a+n*q) for n in indices],
                                block=(i,j,k), c=str(F(p,r)), T=str(T),
                                L=L, D=D, start=s)
        if m == len(benchmark):
            # Is this window a rational-square rescaling of an integer
            # translate of 1+24n?
            offset, rem = divmod(24*a-q, 24*q)
            if rem == 0 and square(24*q):
                tie_offsets.add(offset)
            else:
                other_ties += 1
                if other_example is None:
                    other_example = (q, a, [n for n in range(N) if square(a+n*q)])
    slope_max_hist[local_max] += 1

print("distinct (slope,start) windows:", sum(window_hist.values()))
print("window hit histogram:", sorted(window_hist.items()))
print("per-slope maximum histogram:", sorted(slope_max_hist.items()))
print("best count and exact witness:", best, best_example)
print("windows beating 13:", sum(v for m,v in window_hist.items() if m > 13))
print("benchmark-equivalent tie offsets:", sorted(tie_offsets))
print("other tie windows:", other_ties, "first example:", other_example)
```
