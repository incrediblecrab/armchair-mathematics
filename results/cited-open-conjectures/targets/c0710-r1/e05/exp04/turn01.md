```python
from collections import Counter
from math import gcd, isqrt, prod

M = (0, 2, 3, 10, 13, 17, 22, 33, 35, 36, 44, 48, 54)
N = 57

def square_hits(a, q):
    hits = []
    for i in range(N):
        x = a + i*q
        if x >= 0:
            r = isqrt(x)
            if r*r == x:
                hits.append((i, r))
    return hits

baseline = square_hits(1, 24)
print("benchmark (index, root):", baseline)

local = {}
for p in range(3, 48, 2):
    if any(p % t == 0 for t in range(2, isqrt(p) + 1)):
        continue
    residues = {x*x % p for x in range(p)}
    local[p] = sum(all((c + d*i) % p in residues for i in M)
                   for c in range(p) for d in range(1, p))
forced = [p for p, count in local.items() if count == 0]
F = 8 * prod(forced)
print("admissible (c,d) counts by prime:", local)
print("forced odd primes:", forced, "F:", F, "max |q|:", 1024*F)

def lower_squares(k):
    # q = 4st with s <= t; the adjacent roots are t-s and t+s.
    factors = Counter([2] + forced)  # factorization of F/4
    rem = k
    p = 2
    while p*p <= rem:
        while rem % p == 0:
            factors[p] += 1
            rem //= p
        p += 1
    if rem > 1:
        factors[rem] += 1
    divisors = [1]
    for p, e in factors.items():
        divisors = [d*p**j for j in range(e+1) for d in divisors]
    n = F*k//4
    return {(n//s - s)**2 for s in divisors if s*s <= n}

total_H = matched_steps = pairs = wins = full_masks = 0
counts, primitive_counts = Counter(), Counter()
best = first_win = None
for k in range(1, 1025):
    q = F*k
    H = lower_squares(k)
    total_H += len(H)
    matched = sorted(h for h in H if h + 33*q in H)
    matched_steps += bool(matched)
    pairs += len(matched)
    for h in matched:
        for a, step in ((h - 2*q, q), (h + 36*q, -q)):
            hits = square_hits(a, step)
            indices = {i for i, r in hits}
            assert {2, 3, 35, 36} <= indices
            count = len(hits)
            counts[count] += 1
            if gcd(a, q) == 1:
                primitive_counts[count] += 1
            full_masks += set(M) <= indices
            record = (count, k, h, a, step, hits)
            if best is None or count > best[0]:
                best = record
            if count > len(baseline):
                wins += 1
                if first_win is None:
                    first_win = record

print("steps tested:", 1024, "sum |H|:", total_H,
      "steps matching both gaps:", matched_steps, "matched (k,h):", pairs)
print("window counts:", sorted(counts.items()),
      "primitive window counts:", sorted(primitive_counts.items()))
print("full-mask windows:", full_masks, "strict wins:", wins)
print("best (count,k,h,a,signed q,index-root pairs):", best)
print("first strict win:", first_win)
```
