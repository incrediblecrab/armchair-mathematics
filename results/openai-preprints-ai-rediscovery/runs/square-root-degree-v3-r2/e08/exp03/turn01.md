```python
from collections import Counter
from fractions import Fraction
import networkx as nx

def union_table(terms):
    unions = [0] * (1 << len(terms))
    c = Counter()
    for j in range(1, len(unions)):
        bit = j & -j
        u = unions[j ^ bit] | terms[bit.bit_length() - 1]
        unions[j] = u
        c[u] += 1 if j.bit_count() % 2 else -1
    return [(u, a) for u, a in c.items() if a]

def evaluate(table, dup=0):
    # dup is zero, or a one-bit mask for an incidence type copied once.
    data = [(u.bit_count() + int(bool(u & dup)), a) for u, a in table]
    d = max((k for k, _ in data), default=0)
    den = 1 << d
    m = sum(a << (d-k) for k, a in data)
    s = sum((2*k*a) << (d-k) for k, a in data)
    assert 0 <= m <= den and s >= 0
    return d, m, s, den

assert evaluate(union_table([0b0011, 0b0110, 0b1100])) == (3, 4, 12, 8)

graphs = [g for g in nx.graph_atlas_g() if 1 <= len(g) <= 6]
counts = Counter()
by_d = {}
best = {}
example = {}
for g in graphs:
    b = len(g)
    edges = sorted(tuple(sorted(e)) for e in g.edges())
    for private in range(1 << b):
        incidences = edges + [(i,) for i in range(b) if private >> i & 1]
        terms = [0] * b
        for t, vertices in enumerate(incidences):
            for i in vertices:
                terms[i] |= 1 << t
        minimal = all(terms) and all(
            terms[i] & ~terms[j] for i in range(b) for j in range(b) if i != j)
        table = union_table(terms)
        for t in range(-1, len(incidences)):
            d, m, s, den = evaluate(table, 0 if t < 0 else 1 << t)
            mass = s + abs(2*m-den)
            D = d + int(d % 2 == 0)
            num, div = mass**2, D*den**2
            counts['tested'] += 1
            counts['minimal'] += int(bool(minimal))
            counts['strict'] += int(num > div)
            counts['equal'] += int(num == div)
            if d < 2:
                continue
            if d not in by_d or mass * by_d[d][1] > by_d[d][0] * den:
                by_d[d] = mass, den
            for key in [(b, 'all'), (b, 'minimal')] if minimal else [(b, 'all')]:
                if key not in best or num * best[key][1] > div * best[key][0]:
                    best[key] = num, div
                    example[key] = (edges, private, None if t < 0 else incidences[t],
                                    d, Fraction(m,den), Fraction(s,den))
print("atlas graphs:", len(graphs), "candidate counts:", dict(counts))
print("maximum lifted mass by original degree:",
      {d:str(Fraction(*by_d[d])) for d in sorted(by_d)})
for key in sorted(best):
    print(key, "best squared ratio for d>=2:", Fraction(*best[key]), example[key])
```
