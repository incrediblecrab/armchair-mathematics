```python
from fractions import Fraction as F
from collections import Counter
from itertools import combinations, permutations

target = F(89, 325)
best = F(1)
attainers = []
scale = 10**9
recip = [0] + [scale // k for k in range(1, 128**2)]
for m in range(2, 128):
    for M in range(m, 128):
        n = m*M
        if n < 6:
            continue
        possible = bytearray(n+1)
        for i in range(1, m+1):
            possible[i:n+1:i] = b"\1" * (n//i)
            # Only the first M multiples can actually occur in this row.
            # Rebuild below with that cap; do not erase other rows' products.
        possible = bytearray(n+1)
        for i in range(1, m+1):
            possible[i:i*M+1:i] = b"\1" * M
        missing = [k for k in range(n//2+1, n-1) if not possible[k]]
        q = len(missing)
        assert 4*q >= n-4*m
        if sum(recip[k] for k in missing)*best.denominator > scale*best.numerator:
            continue
        L = sum((F(1,k) for k in missing), F())
        if target <= L <= best:
            if L < best:
                best, attainers = L, []
            attainers.append((m,M,missing))
print("least bound among sieve exclusions in finite box:", best, attainers)

# For M >= 128, q/n >= 1/4 - 1/M and the distinct missing k
# have average at most n-q/2. Cauchy-Schwarz then bounds sum(1/k).
u = F(1,4) - F(1,128)
tail = u/(1-u/2)
print("infinite-tail lower bound:", tail, "margin:", tail-target)

X = frozenset(range(6))
omega = {frozenset((T, X-T)) for c in combinations(X,3) for T in [frozenset(c)]}
deranging_types = Counter()
covered = 0
for p in permutations(range(6)):
    if sum(p[i]>p[j] for i,j in combinations(range(6),2)) % 2:
        continue
    if any(frozenset(frozenset(p[i] for i in T) for T in P) == P for P in omega):
        covered += 1
        continue
    unseen, lengths = set(X), []
    while unseen:
        x = next(iter(unseen))
        k = 0
        while x in unseen:
            unseen.remove(x)
            x, k = p[x], k+1
        lengths.append(k)
    deranging_types[tuple(sorted(lengths))] += 1
D = sum(deranging_types.values())
print("(3,2) direct action: degree, covered, D, delta, deranging types:",
      len(omega), covered, D, F(D,covered+D), dict(deranging_types))
print("certified whole-family lower bound:", min(tail, best, F(2,5)))
```
