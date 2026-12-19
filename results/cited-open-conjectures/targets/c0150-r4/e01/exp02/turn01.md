```python
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb, prod

import networkx as nx
import sympy as sp

p, t = 1_000_000_007, 2
moment = [0] + [pow(1 - pow(t, k, p), -1, p) for k in range(1, 16)]

def rooted(G, v, parent=None):
    return tuple(sorted(rooted(G, w, v) for w in G[v] if w != parent))

def code(T):
    return "(" + "".join(map(code, T)) + ")"

@cache
def evaluate(T):
    # F_T(q^c) counts colorings with root color c. A child U contributes
    # P_U - F_U(q^c); summing z^k over z=q^c contributes 1/(1-q^k).
    f = [0, 1]
    for U in T:
        g, total = evaluate(U)
        allowed = [total] + [-x for x in g[1:]]
        h = [0] * (len(f) + len(g) - 1)
        for i, a in enumerate(f):
            for j, b in enumerate(allowed):
                h[i + j] += a * b
        f = [x % p for x in h]
    return tuple(f), sum(a * moment[k] for k, a in enumerate(f)) % p

q = sp.symbols("q")
def poly(x):
    return sp.Poly(x, q, domain=sp.ZZ)

@cache
def factor(k):
    return poly(1 - q**k)

@cache
def denominator(n):
    return prod((factor(k) for k in range(1, n + 1)), start=poly(1))

@cache
def cleared_term(parts):
    h = denominator(sum(parts))
    for k in parts:
        h = h.exquo(factor(k))
    return h

@cache
def numerator(T):
    # Independent edge inclusion-exclusion: selected edges impose equality.
    parent = []
    def visit(U, par):
        v = len(parent)
        parent.append(par)
        for W in U:
            visit(W, v)
    visit(T, -1)
    n = len(parent)
    counts = Counter()
    for mask in range(1 << (n - 1)):
        sizes, parts = [1] * n, []
        for v in range(n - 1, 0, -1):
            if mask & (1 << (v - 1)):
                sizes[parent[v]] += sizes[v]
            else:
                parts.append(sizes[v])
        parts.append(sizes[0])
        counts[tuple(sorted(parts))] += (-1)**mask.bit_count()
    N = sum((c * cleared_term(s) for s, c in counts.items() if c), poly(0))
    assert (int(N.eval(t)) - evaluate(T)[1] * int(denominator(n).eval(t))) % p == 0
    return N

for r, expected in [(6, 20), (7, 48)]:
    limbs = sorted({rooted(G, v) for G in nx.nonisomorphic_trees(r) for v in G})
    assert len(limbs) == expected
    hubs = {(i, j): (limbs[i], limbs[j]) for i, j in combinations(range(expected), 2)}
    P = {ij: evaluate(H)[1] for ij, H in hubs.items()}
    numerator(hubs[0, expected - 1])  # Cross-check the recurrence even without ties.

    quartets = comparisons = ties = identities = 0
    difference_product = 1
    for a, b, c, d in combinations(range(expected), 4):
        quartets += 1
        pairings = (((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c)))
        values = [P[x] * P[y] % p for x, y in pairings]
        for i, j in ((0, 1), (0, 2), (1, 2)):
            comparisons += 1
            delta = (values[i] - values[j]) % p
            if delta:
                difference_product = difference_product * delta % p
                continue
            ties += 1
            x, y = pairings[i]
            u, v = pairings[j]
            L = numerator(hubs[x]) * numerator(hubs[y])
            R = numerator(hubs[u]) * numerator(hubs[v])
            if L == R:
                identities += 1
                if identities == 1:
                    print("EXACT IDENTITY; limbs A,B,C,D:", [code(limbs[k]) for k in (a,b,c,d)])
                    print("pairings:", ["AB|CD", "AC|BD", "AD|BC"][i],
                          ["AB|CD", "AC|BD", "AD|BC"][j])
                    print("common numerator over D_%d^2, low degree first:" % (2*r+1),
                          list(reversed(L.all_coeffs())))
            elif ties == 1:
                k = min(m[0] for m, coeff in (L-R).terms())
                print("False modular tie; first unequal numerator coefficient:", k, L.nth(k), R.nth(k))
    assert quartets == comb(expected, 4) and comparisons == 3 * quartets
    print(dict(r=r, vertices=4*r+2, rooted_limbs=expected, hubs=len(P), quartets=quartets,
               comparisons=comparisons, modular_ties=ties, exact_identities=identities,
               product_of_nonzero_differences_mod_p=difference_product))
```
