```python
from fractions import Fraction
from math import comb

B = (0, 1, 4, 6)
first = {}
for m in range(2, 129):
    n = 7*m + 8
    T = [sum(1 << ((b+t) % n) for b in B) for t in range(n)]
    A = T[:7*m+1:7]
    U = sum(A[1:])
    assert (U | A[0]).bit_count() == 4*(m+1)

    # Every accepted set contains at least one of these minimal generators.
    generators = [U] + [A[0] | a for a in A[1:]]
    W = [{t for t, block in enumerate(T) if g & block == block}
         for g in generators]
    assert W[0] == set(range(7, 7*m+1, 7))
    assert all(x & y for i, x in enumerate(W) for y in W[i:])
    assert not set.intersection(*W)

    # Count by the exact number k of complete auxiliary blocks.
    free = n - 4*(m+1)
    size = (1 << free) * sum(comb(m, k) * 15**(m-k) *
                              (16 if k == m else 1) for k in range(1, m+1))
    benchmark = 1 << (n-4)
    deficit = Fraction(benchmark-size, benchmark)
    assert deficit == Fraction(15**m-15, 16**m) > 0
    for q in (10, 100, 1000):
        if q*deficit < 1:
            first.setdefault(q, m)

    if m == 2:
        # Independently enumerate every subset, including every discarded pivot set.
        counted = lost = gained = restorable = 0
        for s in range(1 << n):
            pivot = s & A[0] == A[0]
            accepted = any(s & g == g for g in generators)
            counted += accepted
            gained += accepted and not pivot
            if pivot and not accepted:
                lost += 1
                restorable += any(s & T[t] == T[t] for t in W[0])
        assert counted == size and restorable == 0
        print("m=2 witness shifts:", [sorted(w) for w in W])
        print("m=2 exhaustive count, lost, gained, restorable:", counted, lost, gained, restorable)
    if m <= 4:
        print("m, n, size, benchmark, ratio:", m, n, size, benchmark, 1-deficit)

print("All generator and exact-count checks passed for 2 <= m <= 128.")
print("First m with relative deficit below 1/q, by q:", first)
```
