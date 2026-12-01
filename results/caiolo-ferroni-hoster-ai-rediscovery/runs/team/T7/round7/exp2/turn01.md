```python
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb
import sympy as sp

k, t = sp.symbols("k t")
edges = list(combinations(range(5), 2))

def graph_rank(mask, ordered_edges):
    components = [1 << i for i in range(5)]
    for j, (u, v) in enumerate(ordered_edges):
        if mask & (1 << j):
            merged = components[u] | components[v]
            for w in range(5):
                if merged & (1 << w):
                    components[w] = merged
    return 5 - len(set(components))

def flags(rank, lower):
    # For each nonempty flag, append its unique last internal flat.
    f = [1] + [0] * ((1 << (rank - 1)) - 1)
    for lower_flags, multiplicity in lower:
        offset = len(lower_flags)  # bit for the last internal rank
        for mask, count in enumerate(lower_flags):
            f[offset + mask] += multiplicity * count
    return tuple(f)

@cache
def proper_flags(i, n):
    # Below a proper-X flat: the subspaces of X times Boolean(n).
    subspaces = ((1,), (1, 1), (1, 3, 1))[i]
    return flags(i + n, (
        (proper_flags(j, m), count * comb(n, m))
        for j, count in enumerate(subspaces) for m in range(n + 1)
        if 0 < j + m < i + n
    ))

def sample(K, rank, closed):
    hist = [Counter() for _ in rank]
    mu = 0
    for s, r in enumerate(rank):
        ordinary = (s >> 2).bit_count()
        for a in (range(1, min(K, 6) + 1) if s & 1 else (0,)):
            for b in (range(1, min(2*K, 6) + 1) if s & 2 else (0,)):
                n = ordinary + a + b
                if n > 6:
                    continue
                ways = comb(K, a) * comb(2*K, b)
                for i, count in enumerate((1, 7, 7)):
                    if i + n and n - r < 3 - i:
                        hist[s][i, n] += count * ways
                # Independent constant-term check by the spanning-subset formula.
                # For n >= 7 the four signed Fano rank sums cancel.
                if r == 4:
                    mu += (-1)**n * ways * sum(w for i, w in
                        enumerate((1, -7, 14, -8)) if i + n >= 7)

    upper = {}
    for q in closed:
        counts = Counter()
        s = q
        while True:
            counts.update(hist[s])
            if s == 0:
                break
            s = (s - 1) & q
        lower = [(proper_flags(i, n), c) for (i, n), c in counts.items()]
        lower.extend((f, 1) for p, f in upper.items() if p & q == p)
        upper[q] = flags(3 + rank[q], lower)

    beta = list(upper[1023])
    for j in range(6):
        for m in range(64):
            if m & (1 << j):
                beta[m] -= beta[m ^ (1 << j)]
    assert min(beta) >= 0
    g = tuple(sum(beta[63 ^ s] for s in range(32)
                  if s.bit_count() == j and not (s & (s << 1)))
              for j in range(4))
    assert g[0] == -mu
    return g

all_samples = {}
for name, e2 in (("adjacent", (0, 2)), ("disjoint", (2, 3))):
    marked = [(0, 1), e2]
    ordered = marked + [e for e in edges if e not in marked]
    rank = [graph_rank(s, ordered) for s in range(1024)]
    closed = sorted((s for s in range(1024) if all(
        rank[s | (1 << j)] > rank[s] for j in range(10) if not s & (1 << j)
    )), key=rank.__getitem__)
    assert len(closed) == 52
    vals = [sample(K, rank, closed) for K in range(1, 7)]
    all_samples[name] = vals
    print(name, "samples k=1..6:", vals, flush=True)

    polys = []
    rows = []
    for col in zip(*vals):
        d = list(col[:5])
        row = []
        while d:
            row.append(d[0])
            d = [y-x for x, y in zip(d, d[1:])]
        rows.append(row)
        p = sp.Poly(sum(c * sp.prod(k-1-h for h in range(j)) / sp.factorial(j)
                        for j, c in enumerate(row)), k)
        assert [p.eval(i) for i in range(1, 7)] == list(col)
        polys.append(p)
    print("rows gamma_0..3, columns binom(k-1,j):", rows)
    G = sum(p.as_expr() * t**j for j, p in enumerate(polys))
    disc = sp.Poly(sp.discriminant(G, t), k)
    for label, p in (("discriminant", disc), ("cubic coefficient", polys[3])):
        print(label, "degree", p.degree(), "value at 1", p.eval(1),
              "all real isolators", p.intervals(eps=sp.Rational(1, 32)),
              "min coefficient after k=1+u", min(p.shift(1).all_coeffs()), flush=True)

    cuts = {}
    for q in sorted({sp.Rational(a, b) for a in range(1, 7) for b in range(1, 33)},
                    key=lambda z: (z.p + z.q, z)):
        coeff = sp.Poly(G.subs(t, -q), k).shift(1).all_coeffs()
        sign = 1 if min(coeff) > 0 else -1 if max(coeff) < 0 else 0
        if sign:
            cuts[q] = sign
    candidates = [(a, b) for a in cuts for b in cuts
                  if a < b and cuts[a] == -1 and cuts[b] == 1]
    if candidates:
        a, b = min(candidates, key=lambda ab: sum(z.p + z.q for z in ab))
        for q in (a, b):
            p = sp.Poly(q.q**3 * G.subs(t, -q), k).shift(1)
            print("cut", q, "scaled coefficients ascending in k-1:", p.all_coeffs()[::-1])
assert all_samples["adjacent"][0] == all_samples["disjoint"][0]
```
