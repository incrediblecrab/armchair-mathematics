```python
import sympy as S
import networkx as nx
from collections import Counter

k, s, x, a, q, y = S.symbols("k s x a q y")
c = S.factor(s*(1-s/k)**2 + (k-s)*(s/k)**2)
B = S.Matrix([[-1, 1], [c, 0]])  # basis: projected neighbor indicator, outside vertex
print("Compression characteristic polynomial:", S.collect(B.charpoly(x).as_expr(), x))
print("Excess c over its endpoint value:", S.factor(c-(k-1)/k))
print("Critical-subgraph bound minus k:", S.factor((k+2)*(k-1)/k-k))
print("At k=3, endpoint c minus (2-sqrt(2)):", S.Rational(2,3)-2+S.sqrt(2))
print("Equal spanning cliques, y=sqrt(d_v/(a-1)):")
print("  (y^2-1)/3 - (y-1)^2 =", S.factor((y*y-1)/3-(y-1)**2))
print("  q/a - 2q/(3(a-1)) =", S.factor(q/a-2*q/(3*(a-1))))
print("  (a-q/(2a))^2 - (a^2-q) =", S.factor((a-q/(2*a))**2-(a*a-q)))

def chromatic(G):
    n = len(G)
    nb = [sum(1 << v for v in G[u]) for u in range(n)]
    independent = [True] * (1 << n)
    chi = [0] * (1 << n)
    for mask in range(1, 1 << n):
        b = mask & -mask
        rest = mask ^ b
        independent[mask] = independent[rest] and not (nb[b.bit_length()-1] & rest)
        best = n
        sub = rest
        while True:
            if independent[sub | b]:
                best = min(best, 1 + chi[rest ^ sub])
            if not sub:
                break
            sub = (sub-1) & rest
        chi[mask] = best
    return chi[-1]

def adjacency(G):
    return S.Matrix([[int(G.has_edge(i,j)) for j in range(len(G))] for i in range(len(G))])

# Rational isolating intervals, including multiplicities. No floating-point spectra.
counts, tight_chi, margins = Counter(), [], []
for G in nx.graph_atlas_g():
    n, m = len(G), G.number_of_edges()
    if n < 2 or 2*m == n*(n-1) or not nx.is_connected(G):
        continue
    K = chromatic(G)
    p = adjacency(G).charpoly(x).as_poly()
    roots = p.intervals(eps=S.Rational(1, 10**9))
    (rho_lo, rho_hi), _ = roots[-1]
    if K == 2:
        lo = hi = S.Integer(m)  # bipartite spectrum is symmetric
    else:
        lo = sum(mult*max(0, -v)**2 for (u,v), mult in roots)
        hi = sum(mult*max(0, -u)**2 for (u,v), mult in roots)
    assert lo >= K and lo-rho_hi >= S.Rational(1,2), (list(G.edges()), lo, K, rho_hi)
    counts[n] += 1
    if lo <= K <= hi:
        tight_chi.append((list(G.edges()), lo, hi, K))
    margins.append((lo-rho_hi, hi-rho_lo, list(G.edges()), p.as_expr()))

best_upper = min(r[1] for r in margins)
print("Certified noncomplete connected graphs by order:", sorted(counts.items()))
print("Possible equality in S_minus >= chi:", tight_chi)
print("Minimizers not separated by intervals for S_minus-rho:")
for lo, hi, edges, poly in margins:
    if lo <= best_upper:
        print("  edges =", edges, "charpoly =", S.factor(poly), "gap in", (lo, hi))

# Directly check every nonempty cross-edge mask between two spanning K_2's.
types = Counter()
for mask in range(1, 16):
    G = nx.Graph([(0,1), (2,3)])
    G.add_edges_from((i,2+j) for i in range(2) for j in range(2) if mask & (1 << (2*i+j)))
    R = S.simplify(sum(1/S.sqrt(G.degree[u]*G.degree[v]) for u,v in G.edges()))
    M = 6-G.number_of_edges()
    assert S.simplify(R**2-M).is_nonnegative
    types[(M, str(R), str(S.factor(adjacency(G).charpoly(x).as_expr())))] += 1
print("Spanning K_2 pairs: (missing edges, exact R, characteristic polynomial): multiplicity")
for key, count in sorted(types.items()):
    print(" ", key, ":", count)
```
