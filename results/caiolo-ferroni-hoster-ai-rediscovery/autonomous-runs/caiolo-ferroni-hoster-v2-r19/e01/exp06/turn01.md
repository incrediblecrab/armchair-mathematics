```python
from collections import Counter
from functools import cache
from math import comb
import sympy as sp

G = (0b1111000,) * 3 + (0b0000111,) * 4

@cache
def flat_types(adj):
    n = len(adj)
    N = 1 << n
    nbr = [0] * N
    connected = set()
    for s in range(1, N):
        v = s & -s
        nbr[s] = nbr[s ^ v] | adj[v.bit_length() - 1]
    for s in range(1, N):
        reach = s & -s
        while True:
            new = reach | (nbr[reach] & s)
            if new == reach:
                break
            reach = new
        if reach == s:
            connected.add(s)

    @cache
    def partitions(s):
        if not s:
            return ((),)
        first = s & -s
        out = []
        b = s
        while b:
            if b & first and b in connected:
                out.extend((b,) + p for p in partitions(s ^ b))
            b = (b - 1) & s
        return tuple(out)

    counts = Counter()
    for s in range(N):  # complement of the zero set
        for p in partitions(s):
            if len(p) == n:
                continue
            q = tuple(sum(1 << j for j, c in enumerate(p)
                          if i != j and nbr[b] & c)
                      for i, b in enumerate(p))
            counts[q, s.bit_count() - len(p)] += 1
    return counts

@cache
def H(adj, m):
    a = len(adj)
    if a == 0:
        return (1,)
    h = [0] * a + [(-1)**a]
    for (q, exponent), count in flat_types(adj).items():
        d = a - len(q)
        weight = -(-1)**d * count * m**exponent
        for k, c in enumerate(H(q, m)):
            for i in range(d + 1):
                h[k + i] += weight * c
    assert h.pop() == 0 and h == h[::-1]
    return tuple(h)

def gamma(h):
    g = []
    for k in range(4):
        g.append(h[k] - sum(comb(6 - 2*i, k - i) * g[i] for i in range(k)))
    assert all(h[k] == sum(g[i] * comb(6 - 2*i, k - i)
                           for i in range(4) if i <= k <= 6-i)
               for k in range(7))
    return g

m = sp.symbols("m")
samples = [gamma(H(G, k)) for k in range(1, 8)]
g = [sp.Poly(sp.interpolate(list(zip(range(1, 8), col)), m), m, domain=sp.ZZ)
     for col in zip(*samples)]
print("gamma rows at m=1,...,7:", samples)
print("gamma coefficient rows in ascending powers of m:")
for p in g:
    print([p.nth(i) for i in range(7)])

# Independent constant-term check: choose k distinct colors on the left
# of K_{3,4}; each right vertex then has t-k choices.
t = sp.symbols("t")
chrom = sum(s * sp.prod(t-i for i in range(k)) * (t-k)**4
            for k, s in [(1, 1), (2, 3), (3, 1)])
assert sp.cancel(g[0].as_expr() + m**7 * chrom.subs(t, -1/m)) == 0

D, C, B, A = g
disc = B**2*C**2 - 4*A*C**3 - 4*B**3*D - 27*A**2*D**2 + 18*A*B*C*D
roots = disc.intervals(eps=sp.Rational(1, 1000))
print("discriminant degree, leading coefficient, value at 1:",
      disc.degree(), disc.LC(), disc.eval(1))
print("all real discriminant roots (isolating intervals, multiplicities):", roots)
shift = sp.Poly(m + 1, m, domain=sp.ZZ)
print("minimum coefficient after m=1+u, for gamma0..3 and discriminant:",
      [min(p.compose(shift).all_coeffs()) for p in [*g, disc]])

tests = {1}
for (lo, hi), _ in roots:
    for k in range(int(sp.floor(lo))-1, int(sp.ceiling(hi))+2):
        if k >= 1:
            tests.add(k)
for k in sorted(tests):
    if disc.eval(k) < 0:
        print("COUNTEREXAMPLE m, H ascending, gamma ascending, discriminant:",
              k, H(G, k), gamma(H(G, k)), disc.eval(k))
        break
else:
    print("No positive integer gain order has negative discriminant.")
```
