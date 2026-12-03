```python
from itertools import combinations
from collections import defaultdict
import sympy as sp

# Exact arithmetic at x = exp(2*pi*i/13), reduced modulo Phi_13.
x = sp.symbols("x")
X = sp.Poly(x, x, domain=sp.ZZ)
phi = sp.Poly(sp.cyclotomic_poly(13, x), x, domain=sp.ZZ)

def C(k):  # 2*cos(2*pi*k/13)
    return (X**(k % 13) + X**((-k) % 13)).rem(phi)

I = (3, 4, 5, 7, 8, 10, 11, 12)
# e=p4-p5, n=p4+p5. Use the explicit normal u=(t*e+pi*n, e·e).
# Twice the dot product at (p_i,h) is pi*B[i] + t*R[i] + h*d.
# Since pi is transcendental and B,R,d are algebraic, the two
# coefficients (of pi and of 1) form an exact equality key.
B = {i: C(i-4) + C(i-5) for i in I}
R = {i: C(i-4) - C(i-5) for i in I}
d = 2*(C(0) - C(1))  # 2*(e·e)
assert not d.is_zero

pairs = [(i, j) for i, j in combinations(I, 2) if B[i] == B[j]]
print("All distinct site pairs with equal pi coefficient:", pairs)
assert pairs == [(4, 5), (10, 12)]
alpha = -C(6)  # 2*cos(pi/13) > 1
assert R[4] - R[5] == d
assert R[12] - R[10] == (alpha*d).rem(phi)
print("Exact collision equations: h5-h4=t; h10-h12=2*cos(pi/13)*t")

for t in (0, 1, 2, 3, 7, 13, 64, 256):
    levels = defaultdict(list)
    for i in I:
        for h in range(t+1 if i in (5, 10) else 1):
            levels[B[i], t*R[i] + h*d].append((i, h))
    collisions = [v for v in levels.values() if len(v) > 1]
    if t:
        assert collisions == [[(4, 0), (5, t)]]
        assert len(levels) == 2*t+7
    print(f"t={t}: N={2*t+8}, m={len(levels)}, collisions={collisions}")

a, b, g, t = sp.symbols("alpha beta gamma t", positive=True)
A, Bsum, Csum, D = 0, 0, 2*t, 0
W = A+Bsum+Csum+D
Q = (a-1)*(Bsum+Csum) + (b-1)*(A+Bsum) + (g-1)*(D+Csum)
print("W =", W, "; Q =", sp.factor(Q), "; Q/W =", sp.simplify(Q/W))
```
