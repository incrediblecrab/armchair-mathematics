```python
from math import isqrt
import sympy as s

# Check a full modulus so the compressed root periods certify every rank.
def root_block(q, period):
    assert q % period == 0
    roots = [x for x in range(1, q + 1) if (x*x - 1) % q == 0]
    block = [x for x in roots if x <= period]
    assert roots == [k*period + x for k in range(q // period) for x in block]
    return block

r, t = root_block(120, 30), root_block(24, 6)
assert (r, t) == ([1, 11, 19, 29], [1, 5])
print("Root blocks: mod 30:", r, "; mod 6:", t)

h = s.symbols("h", integer=True, positive=True)
# At rank 4h+1, skip h complete candidate blocks or 2h benchmark blocks.
W = s.factor(((30*h + r[0])**2 - 1) / 120)
b = s.factor(((12*h + t[0])**2 - 1) / 24)
gap = s.factor(W - b)
print("W =", W, "; b_m =", b, "; W-b_m =", gap)
print("W/b_m =", s.cancel(W/b), "; limit =", s.limit(W/b, h, s.oo))
print("span coefficients W/m², b_m/m²:",
      *(s.limit(z/(4*h+1)**2, h, s.oo) for z in (W, b)))

def Q(N, q):
    return sum(isqrt(1 + q*n)**2 == 1 + q*n for n in range(N))

print("h m W b_m N=max(6,W+1) Q120(N) Q24(N)")
for k in (0, 1, 2, 3, 4, 10, 50):
    m = 4*k + 1
    w, bm = (int(z.subs(h, k)) for z in (W, b))
    assert Q(w, 120) == Q(bm, 24) == m-1
    assert Q(w+1, 120) == Q(bm+1, 24) == m
    N = max(6, w+1)
    print(k, m, w, bm, N, Q(N, 120), Q(N, 24))
```
