```python
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb
import networkx as nx

def adjacency(n, edges):
    a = [0] * n
    for i, j in edges:
        a[i] |= 1 << j
        a[j] |= 1 << i
    return a

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def counter(a):
    @cache
    def p(s):
        if not s:
            return 1
        i = (s & -s).bit_length() - 1
        t = s ^ (1 << i)
        return sum(p(t ^ (1 << j)) for j in bits(t & a[i]))
    return p

# Census of H[B] rooted at b0, the endpoint of the sole crossing G-edge.
# The seven B-side residual capacities are 5 at b0 and 4 elsewhere.
census = Counter()
budget = {}
for h in nx.graph_atlas_g():
    if len(h) != 7:
        continue
    a = adjacency(7, nx.complement(h).edges())
    p = counter(a)
    D = {i for i in range(7) if p(127 ^ (1 << i))}
    roots = {i for i in D if h.degree(i) <= 5 and
             all(h.degree(j) <= 4 for j in range(7) if j != i)}
    if not roots:
        continue
    orbit = {i: {i} for i in roots}
    for perm in nx.algorithms.isomorphism.GraphMatcher(h, h).isomorphisms_iter():
        for i in roots:
            orbit[i].add(perm[i])
    for i in roots:
        if i != min(orbit[i]):
            continue
        d = h.degree(i)
        census[d, len(D)] += 1
        key = (d, len(D))
        budget[key] = max(budget.get(key, -1), 29 - 2*h.number_of_edges())
print("Rooted census: (root degree, |D|), number of types, max B-to-outsider slots")
for key in sorted(census):
    print(key, census[key], budget[key])

# Test a boundary case of the simultaneous-witness hypothesis:
# ordinary rows 0..3, exceptional row 4, B=5..11 rooted at 5.
# The ordinary rows spend both slack incidences inside their own four-set.
H = set(combinations(range(4), 2)) - {(0, 1), (2, 3)}
H |= {(i, j) for i in range(5) for j in range(5, 12) if (i, j) != (4, 5)}
G = set(combinations(range(24), 2)) - H
ha = adjacency(24, H)
ga = adjacency(24, G)
print("G minimum degree, minimum H-codegree on G, root codegree:",
      min(v.bit_count() for v in ga),
      min((ha[i] & ha[j]).bit_count() for i, j in G),
      (ha[4] & ha[5]).bit_count())

# The 12 outsiders are interchangeable universal vertices. Count labeled
# matchings exactly; r is a root-vertex mask and t the number of outsiders.
@cache
def pm(r, t):
    if not r:
        return 1 if t == 0 else (t - 1)*pm(0, t - 2) if t >= 2 else 0
    i = (r & -r).bit_length() - 1
    s = r ^ (1 << i)
    return (sum(pm(s ^ (1 << j), t) for j in bits(s & ga[i])) +
            (t*pm(s, t - 1) if t else 0))

cases = []
for r in range(4096):
    t = 12 - r.bit_count()
    cases.append((r, t, pm(r, t), pm(4095 ^ r, 12 - t)))
print("labeled halves, nonmatching halves, directed closure failures:",
      sum(comb(12,t) for r,t,p,q in cases),
      sum(comb(12,t) for r,t,p,q in cases if not p),
      sum(comb(12,t) for r,t,p,q in cases if q and not p))

# Every G-edge, grouped only by permutations of the universal outsiders.
hist = Counter()
positive = []
for i,j in sorted(G):
    if j >= 12 and ((i < 12 and j != 12) or (i >= 12 and (i,j) != (12,13))):
        continue
    rm = sum(1 << x for x in (i,j) if x < 12)
    out = int(i >= 12) + int(j >= 12)
    count = 0
    first = None
    for r,t,p,q in cases:
        if r & rm != rm or t < out or not p or not q:
            continue
        reduced = pm(r ^ rm, t - out)
        if p == reduced:
            count += comb(12 - out, t - out)
            if first is None or r == 4095:
                first = (hex(r), t, p, reduced, q)
    mult = (1,12,66)[out]
    hist[count] += mult
    if count:
        positive.append(((i,j), mult, count, first))
print("eligible forcing halves per edge -> number of G-edges:", sorted(hist.items()))
print("positive representatives: edge, multiplicity, witness count, (mask,t,p,p_reduced,p_comp)")
for row in positive:
    print(row)
```
