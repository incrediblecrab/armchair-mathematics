```python
from functools import cache
from collections import defaultdict
import sympy as sp

m = sp.symbols("m")
cycle = [(i, (i + 1) % 6) for i in range(6)]
squares = [(0, 1), (1, 2), (2, 3), (3, 0), (3, 4), (4, 5), (5, 2)]

def flat_types(edges, marked):
    adj = [0] * 6
    for i, j in edges:
        adj[i] |= 1 << j
        adj[j] |= 1 << i

    def connected(B):
        seen = B & -B
        while True:
            new = seen
            for i in range(6):
                if seen & (1 << i):
                    new |= adj[i] & B
            if new == seen:
                return seen == B
            seen = new

    @cache
    def partitions(U):
        if not U:
            return [()]
        out = []
        B = U
        while B:
            if B & (U & -U) and connected(B):
                out.extend((B,) + p for p in partitions(U ^ B))
            B = (B - 1) & U
        return out

    types = sorted((6 - len(p), Z, p) for Z in range(64)
                   if marked or all(adj[i] & Z for i in range(6) if Z & (1 << i))
                   for p in partitions(63 ^ Z))
    up = [[] for _ in types]
    for i, (r, Z, p) in enumerate(types):
        for j, (s, W, q) in enumerate(types):
            if s <= r or Z & ~W:
                continue
            live = [B for B in p if B & ~W]
            if all(any(B & C == B for C in q) for B in live):
                e = len(live) - len(q)
                assert 0 <= e <= s - r
                up[i].append((j, e))
    return [t[0] for t in types], up

def gamma(ranks, up, order):
    N = len(up)
    flags = [defaultdict(int) for _ in up]
    flags[0][0] = 1
    for i, row in enumerate(up):
        for j, e in row:
            bit = 0 if j == N - 1 else 1 << (ranks[j] - 1)
            w = order ** e
            for S, n in flags[i].items():
                flags[j][S | bit] += w * n
    beta = [flags[-1][S] for S in range(32)]
    for bit in (1, 2, 4, 8, 16):
        for S in range(32):
            if S & bit:
                beta[S] -= beta[S ^ bit]
    assert min(beta) >= 0
    g = [0, 0, 0]
    for S in range(16):
        if not S & (S << 1):
            g[S.bit_count()] += beta[31 ^ S]

    # Independent check from the kernel inverse. For Z(q) the rank-weighted
    # zeta matrix, (Z(-1)-x Z(-x)) H* = (1-x) Z(-x).
    for x in (0, 2, 3):
        h = [0] * N
        for i in reversed(range(N)):
            h[i] = (-x) ** (6 - ranks[i])
            for j, e in up[i]:
                d = ranks[j] - ranks[i]
                h[i] -= order**e * (-1)**d * sum(x**k for k in range(d + 1)) * h[j]
        assert h[0] == sum(v * x**k * (1+x)**(5-2*k) for k, v in enumerate(g))
    return tuple(g)

for name, edges, marked, start in [
    ("unmarked C6", cycle, False, 2),
    ("marked squares 12341 and 34563", squares, True, 1)
]:
    ranks, up = flat_types(edges, marked)
    orders = range(start, start + 6)
    rows = [gamma(ranks, up, u) for u in orders]
    print(name, "types by rank:", [ranks.count(i) for i in range(7)])
    print("m -> (a,b,c):", list(zip(orders, rows)))
    a, b, c = [sp.interpolate(list(zip(orders, col)), m).expand() for col in zip(*rows)]
    print("(a,b,c) in m:", tuple(map(sp.factor, (a, b, c))))
    D = sp.Poly(b*b - 4*a*c, m)
    print("D factored:", sp.factor(D.as_expr()))
    roots = D.intervals(eps=sp.Rational(1, 1000))
    print("all real roots of D (isolators, multiplicities):", roots)
    print("D(start):", D.eval(start))
    shifted = D.shift(start).all_coeffs()
    print("D(m+start) coefficients descending:", shifted)
    bound = max([start] + [int(sp.ceiling(R)) + 1 for (_, R), _ in roots])
    bad = [u for u in range(start, bound + 1) if D.eval(u) < 0]
    print("negative integer orders through", bound, ":", bad,
          "; sign thereafter:", sp.sign(D.LC()))
    if bad or D.LC() < 0:
        u = bad[0] if bad else bound + 1
        A, B, C = [p.subs(m, u) for p in (a, b, c)]
        x = sp.symbols("x")
        print("witness m, D, H*:", u, D.eval(u),
              sp.expand(A*(1+x)**5 + B*x*(1+x)**3 + C*x*x*(1+x)))
```
