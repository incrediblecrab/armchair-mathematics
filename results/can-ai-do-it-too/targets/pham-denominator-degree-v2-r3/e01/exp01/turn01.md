```python
from math import comb
import sympy as sp

S, T = "WBB", "WWBB"
U, V = S + T, T + S
P = U + U + V + V
p, D = len(P), 84
roots = {P[i:] + P[:i] for i in range(p)}
assert len(roots) == p == 28

walk = [0] * (D + 1)
for root in sorted(roots):
    b = tuple(int(c == "B") for c in root)
    first_bound = 2 - b[-1]
    dp = {(0, 0): [1] + [0] * D}
    for h in range(2 * D + 1):
        cap = b[0] if h == 0 else 1 - b[(h - 1) % p] + b[h % p]
        nxt = {}
        for (a, z), counts in dp.items():
            slots = a + z + int(h <= first_bound)
            for r in range((cap if slots else 0) + 1):
                weight = comb(slots + r - 1, r) if r else 1
                dest = nxt.setdefault((z, r), [0] * (D + 1))
                for d in range(D + 1 - r):
                    dest[d + r] += weight * counts[d]
        dp = nxt
    for counts in dp.values():
        for d, v in enumerate(counts):
            walk[d] += v
level = [walk[0]] + [walk[d] - walk[d - 1] for d in range(1, D + 1)]

# Independent low-depth check using ordinary partitions and distinct part sizes.
front = {tuple(v for i, c in enumerate(root, 1)
               if (v := p - i + int(c == "B")) > 0) for root in roots}
for d in range(8):
    assert len(front) == walk[d], (d, len(front), walk[d])
    if d == 7:
        break
    nxt = set()
    for lam in front:
        for i, L in enumerate(lam):
            if L < len(lam) - 1:
                break
            if i and L == lam[i - 1]:
                continue
            child = tuple(t + 1 for t in lam[:i] + lam[i + 1:]) + (1,) * (L - len(lam) + 1)
            nxt.add(child)
    front = nxt

x = sp.symbols("x")
F = (x**2 + 2*x**3) * (x**2 + 2*x**3 + 3*x**4)
Q = sp.Poly((1 - F) * (1 + F**2), x)
q = list(reversed(Q.all_coeffs()))
res = [sum(q[j] * level[d - j] for j in range(min(d, Q.degree()) + 1))
       for d in range(D + 1)]
R = sp.Poly.from_list(res[::-1], x)
g = sp.gcd(R, Q)
print("P, rotations:", P, len(roots))
print("H coefficients 0..10:", level[:11])
print("H coefficient 84:", level[84])
print("QH coefficients through last nonzero (ascending):", R.all_coeffs()[::-1])
print("QH verified zero range:", (R.degree() + 1, D))
print("gcd(R,Q):", g.as_expr())
print("reduced degrees:", R.exquo(g).degree(), Q.exquo(g).degree())
print("direct partition counts agree through depth 7")
```
