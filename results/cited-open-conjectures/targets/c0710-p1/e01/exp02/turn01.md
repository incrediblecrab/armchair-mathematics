```python
from math import isqrt
import sympy as sp

t = sp.symbols("t", integer=True, nonnegative=True)
spans = {}
for q, period in [(120, 30), (24, 12)]:
    roots = [x for x in range(q) if x*x % q == 1]
    residues = [x for x in roots if x < period]
    assert q % period == 0
    assert roots == [b + r for b in range(0, q, period) for r in residues]
    assert len(residues) == 4 and residues[0] == 1
    # After t complete blocks of four roots, the next root gives hit 4t+1.
    x = period*t + residues[0]
    spans[q] = sp.expand((x*x - 1)/q)
    print(f"q={q}: roots mod {period} = {residues}; root no. 4t+1 = {x}; index = {sp.factor(spans[q])}")

L, H = spans[120], spans[24]
gap = sp.factor(L - H)
print("excess terms to reach 4t+1 squares:", gap)
print("excess at t=u+1 (u>=0):", sp.expand(gap.subs(t, sp.Symbol("u") + 1)))
print("limiting ratio of lengths:", sp.limit((L+1)/(H+1), t, sp.oo))

def count(N, q):
    return sum(isqrt(1 + q*n)**2 == 1 + q*n for n in range(N))

print("t k first_N120 first_N24 Q120_at_first_N120 Q24_at_first_N120")
for v in (1, 2, 3, 4, 10, 100):
    k = 4*v + 1
    A, B = (int(s.subs(t, v)) + 1 for s in (L, H))
    assert (count(A-1, 120), count(A, 120)) == (k-1, k)
    assert (count(B-1, 24), count(B, 24)) == (k-1, k)
    print(v, k, A, B, count(A, 120), count(A, 24))
```
