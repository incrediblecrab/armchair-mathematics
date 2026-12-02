```python
from itertools import product, combinations
from math import comb
import sympy as sp

C = [[0] * 64 for _ in range(7)]
C[0][0] = 1  # The empty flag has empty support.
for b in range(1, 7):
    flats = []
    for cols in product(range(8), repeat=b):
        # cols[j] is the three-bit left neighborhood of right vertex j.
        # Nonempty neighborhoods of distinct components must be disjoint.
        blocks = set(cols) - {0}
        if any(u & v for u, v in combinations(blocks, 2)):
            continue
        touched = b - cols.count(0)
        rank = touched + sum(u.bit_count() - 1 for u in blocks)
        if 1 <= rank <= 6:
            edges = sum(u << (3*j) for j, u in enumerate(cols))
            flats.append((rank, edges, touched == b))
    ending = {}
    for rank, edges, full_support in sorted(flats):
        bit = 1 << (rank - 1)
        flags = {bit: 1}
        sub = (edges - 1) & edges
        while sub:
            if sub in ending:
                for T, count in ending[sub].items():
                    flags[bit | T] = flags.get(bit | T, 0) + count
            sub = (sub - 1) & edges
        ending[edges] = flags
        if full_support:
            for T, count in flags.items():
                C[b][T] += count

rows = []
for counts in C:
    h = counts.copy()
    for j in range(6):
        bit = 1 << j
        for T in range(64):
            if T & bit:
                h[T] -= h[T ^ bit]
    g = [0] * 4
    for S in range(32):  # stable subsets of ranks 1,...,5
        if not (S & (S << 1)):
            g[S.bit_count()] += h[63 ^ S]
    rows.append(g)

    # Independent check from the incidence inverse. With A=sign(zeta),
    # B=sign(rev(zeta)), the twisted kernel is B^{-1}A and
    # H*=((xB-A)/(x-1))^{-1}B. Expand the inverse along strict chains.
    for x in range(7):  # seven exact values determine the degree-six polynomial
        direct = 0
        for T, count in enumerate(counts):
            ranks = [0] + [j+1 for j in range(6) if T & (1 << j)] + [7]
            gaps = [v-u for u, v in zip(ranks, ranks[1:])]
            weight = (-1)**T.bit_count() * sum(x**i for i in range(gaps[-1]))
            for d in gaps[:-1]:
                weight *= sum(x**i for i in range(d+1))
            direct += count * weight
        assert direct == sum(g[k]*x**k*(1+x)**(6-2*k) for k in range(4))

print("b, C_b({6}), C_b([6]), binomial-basis row for gamma[0..3]")
for b, row in enumerate(rows):
    print(b, C[b][32], C[b][63], row)

n = sp.symbols("n")
P = lambda expr: sp.Poly(expr, n, domain=sp.QQ)
basis = [P(1)]
for b in range(1, 7):
    basis.append((basis[-1] * P(n-b+1)).mul_ground(sp.Rational(1, b)))
a0, a1, a2, a3 = [sum((basis[b]*rows[b][k] for b in range(7)), P(0))
                   for k in range(4)]
D = a2**2*a1**2 - 4*a3*a1**3 - 4*a2**3*a0 - 27*a3**2*a0**2 + 18*a3*a2*a1*a0
content, prim = D.primitive()
print("discriminant degree, content, primitive leading coefficient:",
      D.degree(), content, prim.LC())
print("exact isolating intervals (n >= 5):",
      prim.intervals(eps=sp.Rational(1, 100), inf=5))
for m in (5, 6):
    print("n, gamma, discriminant:", m, [p.eval(m) for p in (a0,a1,a2,a3)], D.eval(m))
    shifted = prim.shift(m).all_coeffs()
    print("signs of primitive D(n+%d), descending:" % m,
          ''.join('+' if v > 0 else '-' if v < 0 else '0' for v in shifted))
print("gamma coefficient signs after shifting n by 6:",
      [[int(sp.sign(v)) for v in p.shift(6).all_coeffs()] for p in (a0,a1,a2,a3)])
```
