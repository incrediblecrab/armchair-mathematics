```python
from fractions import Fraction
from math import factorial
from sympy.utilities.iterables import partitions

ns = [3, *range(5, 51)]
fac = [factorial(i) for i in range(max(ns) + 1)]
target = Fraction(89, 325)

def even_types(n):
    for m in partitions(n):
        if (n - sum(m.values())) % 2:
            continue
        z, reachable = 1, 1
        for length, copies in m.items():
            z *= length**copies * fac[copies]
            for _ in range(copies):
                reachable |= reachable << length
        yield m, fac[n] // z, reachable

delta = {}
for n in ns:
    order = fac[n] // 2
    counts = [0] * (n // 2 + 1)
    mass = 0
    for _, size, reachable in even_types(n):
        mass += size
        missing = ((1 << len(counts)) - 1) & ~reachable
        while missing:
            bit = missing & -missing
            counts[bit.bit_length() - 1] += size
            missing -= bit
    assert mass == order
    for k in range(1, len(counts)):
        delta[n, k] = Fraction(counts[k], order)
    if n <= 8:
        print(f"A_{n}, k=1..{n//2}:", ", ".join(str(delta[n,k]) for k in range(1, len(counts))))

print("Tested (n,k) up to complementation:", len(delta))
print("Below 89/325:", sum(v < target for v in delta.values()))
for label, kmin in [("all", 1), ("excluding singletons and their complements", 2)]:
    best = min(v for (n, k), v in delta.items() if k >= kmin)
    ties = [(n, k) for (n, k), v in delta.items() if k >= kmin and v == best]
    print(label, "minimum:", best, "at", ties, "margin:", best - target)
    n, k = ties[0]
    terms = [(dict(sorted(m.items())), size) for m, size, r in even_types(n)
             if not (r & (1 << k))]
    print("Certificate for", (n, k), "(length:multiplicity, count):", terms)
    print("Total derangements / group order:", sum(s for _, s in terms), "/", fac[n] // 2)
print("n where k=1 does not attain the row minimum:",
      [n for n in ns if delta[n, 1] > min(delta[n, k] for k in range(1, n//2 + 1))])
print("Theorem 3.4 uniform margin:", Fraction(1, 3) - target)
```
