```python
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, combinations_with_replacement as multisets, product
from math import isqrt
import networkx as nx
import sympy as sp

x = sp.symbols("x")
S = 10**6
P = nx.path_graph(3)
D = nx.complete_graph(4)
D.remove_edge(0, 1)

def coefficients(G):
    n = len(G)
    A = sp.Matrix(n, n, lambda i, j: int(G.has_edge(i, j)))
    return tuple(A.charpoly(x).all_coeffs())

@lru_cache(None)
def spectrum(c):
    p = sp.Poly.from_list(list(c), x, domain=sp.ZZ)
    return [ab for ab, mult in p.intervals(eps=sp.Rational(1, 10**10))
            for _ in range(mult)]

def margin(c):
    roots = spectrum(c)
    lo = sum(min(b, 0)**2 for a, b in roots) - roots[-1][1] - 1
    hi = sum(min(a, 0)**2 for a, b in roots) - roots[-1][0] - 1
    return lo, hi

# Clear the positive denominator in the y >= sqrt(3) test.
# The resulting expression is concave in r, so both endpoints suffice.
h = sp.symbols("h", nonnegative=True)
k = h + 6
a = sp.sqrt(3)
for r in (2, k - 1):
    f = sp.Poly(sp.expand((r - (3 - a))*(k - 1 + a) - r*r), h)
    print("sqrt(3) endpoint coefficients, k=6+h:", f.all_coeffs())
    assert all(v.is_positive for v in f.all_coeffs())

# In the one-neighbor fringe, the Perron increment is at most
# (k-1)/(k*(k-2)-(k-1)). Check it is less than 1/3 throughout.
f = sp.Poly(sp.expand(k*(k-2) - 4*(k-1)), h)
assert all(v > 0 for v in f.all_coeffs())
print("Perron bound cleared polynomial:", f.as_expr())
print("C5 characteristic polynomial:", sp.factor(nx_to_poly := sp.Poly.from_list(
    list(coefficients(nx.cycle_graph(5))), x).as_expr()))

# All connected extensions of K_k by 1,...,k-1 extra edges, k <= 5.
# Enumerate the exterior up to isomorphism and the clique vertices up
# to permutation. No assumption on the exterior edges is needed here.
atlas = nx.graph_atlas_g()
for k in range(2, 6):
    seen, failures, unresolved, best = 0, {}, [], None
    for v in range(1, k):
        for B in (G for G in atlas if len(G) == v):
            budget = k - 1 - B.number_of_edges()
            if budget < 1:
                continue
            masks = [z for z in range(1 << v) if z.bit_count() <= budget]
            for cols in multisets(masks, k):
                if not 1 <= sum(z.bit_count() for z in cols) <= budget:
                    continue
                G = nx.complete_graph(k)
                G.add_nodes_from(range(k, k+v))
                G.add_edges_from((k+i, k+j) for i, j in B.edges())
                G.add_edges_from((i, k+j) for i, z in enumerate(cols)
                                 for j in range(v) if z >> j & 1)
                if not nx.is_connected(G):
                    continue
                seen += 1
                c = coefficients(G)
                lo, hi = margin(c)
                if hi < 0:
                    name = ("P3" if nx.is_isomorphic(G, P) else
                            "diamond" if nx.is_isomorphic(G, D) else "NEW")
                    failures[(name, c)] = (sorted(G.edges()), lo, hi)
                elif lo <= 0:
                    unresolved.append((sorted(G.edges()), c, lo, hi))
                elif best is None or lo < best[0]:
                    best = (lo, hi, sorted(G.edges()), c)
    print("clique size", k, "patterns", seen, "negative margins", failures,
          "unresolved", unresolved)
    if best:
        lo, hi, edges, c = best
        print("smallest positive margin in millionths:",
              (sp.floor(S*lo), sp.ceiling(S*hi)), "edges", edges, "charpoly", c)

# Remaining nodal pairs: an exception paired with a clique or an exception.
# Test R >= 1 + min(part radii) first, using rational UPPER bounds on
# those radii. If that fails, isolate the actual second eigenvalue.
exceptions = [
    ("P3", P, F(17, 12), ((0, 2), (1,))),
    ("diamond", D, F(41, 16), ((0, 1), (2, 3))),
]
assert F(17, 12)**2 > 2 and (2*F(41, 16)-1)**2 > 17
assert (1+F(41, 16))**2 < 13  # n >= 14 covered by R >= sqrt(n-1)

weights = [0] + [isqrt(S*S // j) for j in range(1, 145)]
checked = fallback = 0
for idx, (name, A, capA, _) in enumerate(exceptions):
    p = len(A)
    partners = exceptions[idx:] + [
        (f"K{b}", nx.complete_graph(b), F(b-1), (tuple(range(b)),))
        for b in range(1, 14-p)
    ]
    for nameB, B, capB, groups in partners:
        b, n = len(B), p + len(B)
        T = 1 + min(capA, capB)
        u, v = T.numerator, T.denominator
        base = list(A.edges()) + [(p+i, p+j) for i, j in B.edges()]
        def hong(m):
            return m*m*v*v >= u*u*(2*m-n+1)
        if (n-1)*v*v >= u*u or hong(len(base)+1):
            continue  # m/sqrt(2m-n+1) is nondecreasing for m >= n-1
        worst, count = None, 0
        pools = [multisets(range(1 << p), len(group)) for group in groups]
        for blocks in product(*pools):
            cols = [0]*b
            for group, block in zip(groups, blocks):
                for j, mask in zip(group, block):
                    cols[j] = mask
            q = sum(z.bit_count() for z in cols)
            if q == 0 or hong(len(base)+q):
                continue
            edges = base + [(i, p+j) for j, z in enumerate(cols)
                            for i in range(p) if z >> i & 1]
            deg = [0]*n
            for i, j in edges:
                deg[i] += 1
                deg[j] += 1
            L = sum(weights[deg[i]*deg[j]] for i, j in edges)
            count += 1
            slack = F(L, S) - T
            if worst is None or slack < worst:
                worst = slack
            if slack < 0:
                fallback += 1
                G = nx.Graph()
                G.add_nodes_from(range(n))
                G.add_edges_from(edges)
                c = coefficients(G)
                tlo, thi = spectrum(c)[-2]
                if sp.Rational(L, S) < 1 + thi:
                    status = ("COUNTEREXAMPLE" if
                              sp.Rational(L+len(edges), S) < 1+tlo
                              else "UNRESOLVED")
                    print(status, "edges", sorted(edges), "degrees", deg,
                          "charpoly", c, "lambda2 interval", (tlo, thi),
                          "R interval", (F(L, S), F(L+len(edges), S)))
        checked += count
        print("pair", name, nameB, "patterns needing edge sums", count,
              "least certified R - target", worst)
print("total residual cross patterns needing edge sums:", checked,
      "needing actual lambda2:", fallback)
```
