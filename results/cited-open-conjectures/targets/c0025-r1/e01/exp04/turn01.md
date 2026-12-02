```python
from fractions import Fraction
from functools import cache
from collections import Counter
from math import factorial, prod

target = Fraction(89, 325)
scale = 10**9
recip = [0] + [scale // k for k in range(1, 128**2 + 1)]
survivors = []
tested = 0

for a in range(2, 128):
    for b in range(a, 128):
        n = a * b
        if n < 6:
            continue
        tested += 1 + (a != b)
        possible = bytearray(n + 1)
        for i in range(1, a + 1):
            possible[i:i*b+1:i] = b"\x01" * b
        forbidden = [k for k in range(n//2 + 1, n - 1) if not possible[k]]
        # Downward rounding can only postpone an exclusion, never cause one.
        if 325 * sum(recip[k] for k in forbidden) >= 89 * scale:
            continue
        L = sum((Fraction(1, k) for k in forbidden), Fraction())
        if L < target:
            survivors.append((a, b, L))
            if a != b:
                survivors.append((b, a, L))

@cache
def parts(n, cap):
    if n == 0:
        return ((),)
    return tuple((i,) + tail for i in range(1, min(n, cap) + 1)
                 for tail in parts(n-i, i))

def count(a, b):
    n = a*b
    packets = [()] + [tuple(tuple(r*x for x in lam) for lam in parts(a, a))
                      for r in range(1, b+1)]
    types = [{()}]
    for j in range(1, b+1):
        types.append({tuple(sorted(t + p))
                      for r in range(1, j+1)
                      for t in types[j-r] for p in packets[r]})
    f = factorial(n)
    even_types = [t for t in types[b] if (n-len(t)) % 2 == 0]
    C = sum(f // prod(i**m * factorial(m) for i, m in Counter(t).items())
            for t in even_types)
    D = f//2 - C
    return Fraction(D, f//2), D, len(even_types)

print("ordered pairs tested:", tested, "survivors:", len(survivors),
      "largest surviving n:", max(a*b for a,b,_ in survivors))
rows = []
for a,b,L in sorted(survivors, key=lambda x: (x[0]*x[1], x[0])):
    if a*b > 48:
        print("pending:", a, b, "long-cycle bound:", L)
        continue
    delta,D,h = count(a,b)
    rows.append((delta,a,b))
    print(f"a={a} b={b} even_covered_types={h} D={D} delta={delta}",
          "COUNTEREXAMPLE" if delta < target else "")
print("smallest fully counted:", min(rows))
```
