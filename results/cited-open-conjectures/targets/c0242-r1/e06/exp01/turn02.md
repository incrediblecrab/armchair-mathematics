```python
from bisect import bisect_right
from collections import Counter
from functools import lru_cache
from math import comb, prod
from sympy import primerange

lo, hi = 8193, 16384
primes = list(primerange(2, hi + 2))
words = ("001", "0011", "000111")
targets = (8240, 8241, *range(8246, 8252))

@lru_cache(None)
def smallrow(s):
    return tuple((-1)**t * comb(s, t) for t in range(s + 1))

def weights(n, anti, ps, lam):
    # Project the two necessary coordinates to M_j + lam*M_{j+2}.
    j = 0 if anti else n % 2
    m = prod(ps)
    H = n - min(ps) + 1
    assert H <= n // 2
    w = [0] * H
    for p in ps:
        s = n - p
        e = (m // p) * pow(m // p, -1, p)
        for t, v in enumerate(smallrow(s)):
            x = s - 2*t
            w[t] += e * ((v * x**j * (1 + lam*x*x)) % p)
    return m, [v % m for v in w]

def possible(n, anti, ps, lam, live):
    m, w = weights(n, anti, ps, lam)
    out = []
    for word, base in live:
        h = len(word)
        p = [int(word[(t + base) % h]) for t in range(len(w))]
        T = sum((2*b - anti)*v for b, v in zip(p, w)) % m
        # Relax ordering between the two intervals, but keep the orientation
        # of each interval. A missed complement rules out every placement.
        changes = {0}
        for q in range(1, h):
            seq = [0]
            acc = 0
            for t, v in enumerate(w):
                diff = int(word[(t + base + q) % h]) - p[t]
                if diff and v:
                    acc = (acc + 2*diff*v) % m
                    seq.append(acc)
            for i, b in enumerate(seq):
                changes.update((b-a) % m for a in seq[:i])
        if any((-T-z) % m in changes for z in changes):
            out.append((word, base))
    return out

# The omitted baseline phases for the two even periods are global output
# complements of the included ones (also for complement-reflected profiles).
bases = [(w, b) for w in words
         for b in range(len(w) if len(w) % 2 else len(w)//2)]

for n in targets:
    i = bisect_right(primes, n)
    for anti in range(1 + n % 2):
        live = bases
        trace = []
        for count in (3, 5, 8, 12):
            live = possible(n, anti, primes[i-count:i], 0, live)
            trace.append((count, len(live)))
            if not live:
                break
        print("first active moment only", n, "anti", anti, trace, "left", live,
              flush=True)

rounds = (3, 5, 8, 12)
hist, left = Counter(), []
adjacent = eligible = rules = 0
for n in range(lo, hi + 1):
    i = bisect_right(primes, n)
    if primes[i-1] >= n-2 or (i < len(primes) and primes[i] == n+1):
        adjacent += 1
        continue
    eligible += 1
    for anti in range(1 + n % 2):
        rules += 1
        live = bases
        for count in rounds:
            new = possible(n, anti, primes[i-count:i], 7919, live)
            hist[count] += len(live) - len(new)
            live = new
            if not live:
                break
        if live:
            left.append((n, anti, live))
    if n % 1024 == 0:
        print("through", n, "unresolved size/rules", len(left), flush=True)
print("range", (lo, hi), "prime-adjacent sizes", adjacent, "other sizes", eligible,
      "other size/rules", rules, "baseline phase classes per rule", len(bases),
      "classes excluded by round", sorted(hist.items()), "unresolved", len(left))
print("first unresolved", left[:40])
```
