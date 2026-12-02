```python
import itertools
import networkx as nx
import sympy as s

print("Nonendpoint candidates for d=1..4:",
      {d: list(range(d // 2 + 1, d - 1)) for d in range(1, 5)})

k, m, x, t = s.symbols("k mu x t")
# Base classes about a root: root, neighbors, remaining vertices.
B = s.Matrix([[0, k, 0], [1, 0, k-1], [0, m, k-m]])
D = s.kronecker_product(s.Matrix([[0, 1], [1, 0]]), B)
# Order: root+, neighbors-, remaining+, remaining-, neighbors+, root-.
order = [0, 4, 2, 5, 1, 3]
Q = D.extract(order, order)
print("Double layer counts (backward, forward):",
      [(Q[i, i-1] if i else 0, Q[i, i+1] if i < 5 else 0) for i in range(6)])

f = t**2 - m*t - (k-m)
char = s.factor(Q.charpoly(x).as_expr())
assert s.expand(char - (x**2-k**2)*f.subs(t, x)*f.subs(t, -x)) == 0
print("Layer characteristic polynomial:", char)
print("f(1), f(k):", s.factor(f.subs(t, 1)), s.factor(f.subs(t, k)))

a, b = t/k, m*(t-1)/(k*(k-1))
u = s.Matrix([1, a, b, -b, -a, -1])
residual = [s.rem(s.together(z).as_numer_denom()[0], f, t) for z in Q*u-t*u]
assert residual == [0]*6
print("Cosine recurrence residual numerators modulo f:", residual)

R = {i: i**2/(1-u[i]) for i in (3, 4, 5)}  # scores divided by 1-a
assert s.cancel(R[5]-R[3] - (7+25*b)/(2*(1+b))) == 0
assert s.cancel(R[4]-R[5] - (7*k-25*t)/(2*(k+t))) == 0
print("Exact normalized gaps: R5-R3=(7+25*b)/(2*(1+b));",
      "R4-R5=(7*k-25*t)/(2*(k+t))")

# Explicit control: double of the disjointness graph on 2-subsets of {0,...,4}.
pairs = list(itertools.combinations(range(5), 2))
G = nx.Graph()
G.add_edges_from(((p, 0), (q, 1)) for p in pairs for q in pairs
                 if set(p).isdisjoint(q))
Q0 = Q.subs({k: 3, m: 1})
for root, dist in nx.all_pairs_shortest_path_length(G):
    assert len(dist) == 20 and max(dist.values()) == 5
    for v, i in dist.items():
        counts = [0]*6
        for w in G[v]:
            counts[dist[w]] += 1
        assert counts == list(Q0.row(i))
theta = sorted(Q0.eigenvals())[-2]
u0 = u.subs({k: 3, m: 1, t: theta})
print("Petersen double: theta1 =", theta, "; cosines =", list(u0))
print("Unscaled equation (2) scores:",
      {i: i**2*(1-u0[1])/(1-u0[i]) for i in (3, 4, 5)})
```
