```python
from collections import Counter
from math import comb, factorial
import sympy as sp

def lattice_count(N, s):
    # Each edge move contributes at most 1 to total positive mass and to
    # each part's absolute mass. Conversely, pair positive and negative
    # units across parts by maximum matching. At total positive mass m,
    # Hall deficiency is max(0, max_part(abs_mass) - m): a set of sources
    # meeting two parts sees every sink. Unmatched units cost two moves
    # each via another part, so the two mass bounds suffice.
    parts = Counter()
    for a in range(-s, s + 1):
        radius = s - abs(a)
        for b in range(-radius, radius + 1):
            p = max(a, 0) + max(b, 0)
            q = max(-a, 0) + max(-b, 0)
            parts[p, q] += 1
    dp = {(0, 0): 1}
    for _ in range(N // 2):  # Both witnesses have even N.
        nxt = Counter()
        for (u, v), count in dp.items():
            for (p, q), ways in parts.items():
                if u+p <= s and v+q <= s:
                    nxt[u+p, v+q] += count * ways
        dp = nxt
    return sum(dp.get((m, m), 0) for m in range(s + 1))

x, y = sp.symbols("x y")
for N, j in [(14, 20), (18, 16)]:
    d, r = N-1, N//2
    counts = [lattice_count(N, s) for s in range(d+1)]
    h = [sum((-1)**i * comb(d+1, i) * counts[k-i] for i in range(k+1))
         for k in range(d+1)]
    assert h == [comb(d, k)**2 - (2*r*comb(d-2, k-1) if 1 <= k < d else 0)
                 for k in range(d+1)]

    # Reconstruct H from its lattice counts, without the P,Q recurrences.
    row, falling, H = counts, sp.Integer(1), sp.Integer(0)
    for k in range(d+1):
        H += sp.Rational(row[0], factorial(k)) * falling
        falling *= x-k
        row = [b-a for a, b in zip(row, row[1:])]
    z = -sp.Rational(1, 2) + sp.I*y
    F = sp.Poly((sp.I**(-d) * H.expand().subs(x, z)).expand(), y, domain=sp.QQ)
    t = sp.Rational(j, 32)
    f, fp, fpp = F.eval(t), F.diff().eval(t), F.diff().diff().eval(t)
    L = fp**2 - f*fpp
    assert L < 0
    print("N, j, y:", N, j, t)
    print("h*:", h)
    print("F, F', F'':", f, fp, fpp)
    print("Laguerre value:", L)
```
