```python
from collections import Counter
from functools import cache
from itertools import accumulate, combinations

import networkx as nx
from sympy import Rational as Q, expand, simplify, sqrt

C = 1 - 2/sqrt(6)
B = expand((1/sqrt(2) - 1/sqrt(3))**2)

def gap_profiles(N):
    for d in range(3, N + 1):
        for sites in combinations(range(1, N), d - 1):
            p = (0,) + sites + (N,)
            gaps = tuple(y - x for x, y in zip(p, p[1:]))
            if gaps == min(s[i:] + s[:i] for s in (gaps, gaps[::-1]) for i in range(d)):
                yield gaps

@cache
def edge_sum(counts):
    return sum(k/sqrt(product) for product, k in counts)

@cache
def predicted_R(N, d, a):
    return expand(Q(N, 2) - C*d + B*a + sqrt(Q(d, 3)))

observed = {}
def measure(gaps):
    N, d, g, a = sum(gaps), len(gaps), max(gaps), gaps.count(1)
    G = nx.cycle_graph(N)
    G.add_edges_from((N, v) for v in accumulate((0,) + gaps[:-1]))
    counts = tuple(sorted(Counter(G.degree[u]*G.degree[v] for u, v in G.edges).items()))
    R = edge_sum(counts)
    ecc = nx.eccentricity(G)
    r = min(ecc.values())
    assert R == predicted_R(N, d, a), (gaps, counts, R, predicted_R(N, d, a))
    assert r == ecc[N] == 1 + g//2, (gaps, r, ecc[N])
    observed.setdefault((d, N - 2*r, a), (R - r, gaps))
    return counts, R, r

checked = 0
for N in range(3, 17):
    for gaps in gap_profiles(N):
        measure(gaps)
        checked += 1
print("Exhaustive cyclic gap profiles through cycle length 16:", checked)

for d in (3, 9, 10, 16, 25):
    for gaps in ((2,)*d, (2*d*d,) + (1,)*(d-1), (2*d*d+1,) + (1,)*(d-1)):
        counts, R, r = measure(gaps)
        print("d, largest gap, unit gaps:", (d, max(gaps), gaps.count(1)),
              "degree-product counts:", counts, "R:", R, "rad:", r,
              "R-N/2:", expand(R - Q(sum(gaps), 2)), "R-rad:", expand(R-r))

minima = {}
for (d, _, _), (margin, gaps) in observed.items():
    if d not in minima or margin < minima[d][0]:
        minima[d] = margin, gaps
d_best = min(minima, key=lambda d: minima[d][0])
margin, gaps = minima[d_best]
print("Smallest measured margin:", margin, "witness gaps:", gaps, "certificate:", measure(gaps))

# Separate the largest gap. S is the total excess over one in the
# other gaps, and q counts how many of those gaps exceed one.
from sympy import symbols
d, g, S, q, parity, unit = symbols("d g S q parity unit", integer=True)
N, a, r = g + d - 1 + S, d - 1 - q + unit, 1 + (g - parity)/2
base = d/3 + sqrt(d/3) - Q(3, 2) - B
residual = expand(N/2 - C*d + B*a + sqrt(d/3) - r - base)
assert expand(residual - ((S-q)/2 + (Q(1,2)-B)*q + parity/2 + B*unit)) == 0
print("Excess above fixed-d minimum: (S-q)/2 + (1/2-B)*q + parity/2 + B*[g=1]")
print("Positive coefficients B, 1/2-B:", B, expand(Q(1,2)-B))
print("Fixed-d minimum at d=3:", simplify(base.subs(d, 3)))
print("Bare-cycle crossover for no unit gaps: d >", simplify(1/(3*C**2)))
```
