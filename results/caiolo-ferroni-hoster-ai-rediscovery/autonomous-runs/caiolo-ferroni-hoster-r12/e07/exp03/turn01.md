```python
from collections import defaultdict
from functools import cache
from math import comb
import sympy as sp

# K is the retained graph. Omit isolated satellites: removing an isolate
# decreases |V| and c(K) equally, so it preserves the corank of the flat.
@cache
def corank(state):
    ab, ac, bc, abc, u, v = state
    edges = [(0, 1)] * u + [(0, 2)] * v
    n = 3
    for count, hubs in zip((ab, ac, bc, abc),
                           ((0, 1), (0, 2), (1, 2), (0, 1, 2))):
        for _ in range(count):
            edges.extend((n, h) for h in hubs)
            n += 1

    def components(skip):
        parent = list(range(n))
        count = n
        for i, (a, b) in enumerate(edges):
            if i == skip:
                continue
            while a != parent[a]:
                a = parent[a]
            while b != parent[b]:
                b = parent[b]
            if a != b:
                parent[a] = b
                count -= 1
        return count

    c = components(-1)
    if any(components(i) != c for i in range(len(edges))):
        return -1
    return len(edges) - n + c

@cache
def thin_sat(q):
    if not any(q):
        return (((0, 0, 0, 0), 1),)
    k = next(i for i, a in enumerate(q) if a)
    smaller = list(q)
    smaller[k] -= 1
    counts = defaultdict(int)
    # Process one fixed labeled satellite, not one orbit of choices.
    for t, w in thin_sat(tuple(smaller)):
        counts[t] += w  # retain no incident edges
        for j in (range(4) if k == 3 else (k,)):
            dest = list(t)
            dest[j] += 1
            counts[tuple(dest)] += w
    return tuple(counts.items())

@cache
def H(state):
    d = corank(state)
    assert d >= 0
    if d == 0:
        assert not any(state)
        return (1,)
    u, v = state[-2:]
    groups = [[0] * max(1, d - gap) for gap in range(d + 1)]
    for sat, w in thin_sat(state[:4]):
        for i in range(u + 1):
            wi = w * comb(u, i)
            for j in range(v + 1):
                t = sat + (i, j)
                if t == state:
                    continue
                e = corank(t)
                if e < 0:
                    continue
                assert e < d
                weight = wi * comb(v, j)
                target = groups[d - e]
                for k, coeff in enumerate(H(t)):
                    target[k] += weight * coeff

    # A H* = Z, where A_gap=(-1)^gap(1+...+x^gap), Z_gap=(-x)^gap.
    h = [0] * d + [(-1)**d]
    for gap in range(1, d + 1):
        for k, coeff in enumerate(groups[gap]):
            delta = (-1)**(gap + 1) * coeff
            for j in range(gap + 1):
                h[k + j] += delta
    assert h.pop() == 0
    assert h == h[::-1]
    return tuple(h)

x = sp.Symbol("x")

def sturm(h):
    P = sp.Poly.from_list(list(reversed(h)), x, domain=sp.ZZ)
    a = P.sqf_part()
    degree = a.degree()
    b = a.diff()
    signs = []
    while not a.is_zero:
        lc = int(sp.sign(a.LC()))
        signs.append((lc * (-1)**a.degree(), int(sp.sign(a.TC())), lc))
        if b.is_zero:
            break
        # A positive-leading divisor makes prem a positive multiple
        # of the ordinary remainder, so primitive reduction preserves signs.
        rem = -a.prem(b if b.LC() > 0 else -b)
        a, b = b, rem.primitive()[1]

    def variations(col):
        col = [s for s in col if s]
        return sum(a != b for a, b in zip(col, col[1:]))
    return degree, tuple(variations(col) for col in zip(*signs))

print("m p s | H* coefficients ascending | sqf degree | V(-inf),V(0),V(+inf)",
      flush=True)
for m in range(3, 7):
    for p, s in ((6, 0), (5, 1), (3, 3)):
        bottom = (0, 0, 0, m, p, s)
        assert corank(bottom) == 2*m + 4
        h = H(bottom)
        # Independent constant-term check: in the cographic characteristic
        # subset expansion only retained forests contribute at x=0.
        # A forest has at most two hub links; a triple satellite uses two.
        mobius_abs = (2**m * (1-p)*(1-s)
                      + m * 2**(m-1) * (2*(p+s)-2)
                      + 6 * comb(m, 2) * 2**(m-2))
        assert h[0] == mobius_abs, (bottom, h[0], mobius_abs)
        deg, V = sturm(h)
        print(m, p, s, "|", h, "|", deg, "|", V, flush=True)
```
