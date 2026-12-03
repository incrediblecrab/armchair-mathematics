```python
from fractions import Fraction as F
from itertools import combinations
import networkx as nx
import sympy as sp

def screen(name, n, edges, trees):
    full = (1 << len(edges)) - 1
    G = nx.Graph()
    G.add_nodes_from(range(n))
    G.add_edges_from(edges)
    degrees = set(dict(G.degree()).values())
    assert len(degrees) == 1
    d = degrees.pop()

    omissions = []
    for indices, weight in trees:
        T = nx.Graph()
        T.add_nodes_from(G)
        T.add_edges_from(edges[i] for i in indices)
        assert nx.is_tree(T)
        mask = sum(1 << i for i in indices)
        omissions.append((full ^ mask, weight))
    assert sum(w for _, w in omissions) == 1
    probs = [sum(w for mask, w in omissions if mask & (1 << i))
             for i in range(len(edges))]

    # For every nonempty subdivision mask, count distinct protected internal
    # leaves in the best tree in this support. Corridor lengths do not enter.
    num, den, witness = 2, 1, None
    for A in range(1, full + 1):
        m = A.bit_count()
        leaves = max((A & mask).bit_count() for mask, _ in omissions)
        if leaves * den < num * m:
            num, den, witness = leaves, m, A

    # Compare exactly to S per subdivided link = 1 + 2/d - 2*sqrt(2/d).
    # All quantities on the sides being squared are nonnegative.
    def covers(p):
        rhs = 1 + F(2, d) - p
        assert rhs >= 0
        return F(8, d) >= rhs * rhs

    assert covers(min(probs)) and covers(F(num, den))
    s = sp.expand((1 - sp.sqrt(sp.Rational(2, d)))**2)
    print(f"{name}: masks={full}, omission probabilities={sorted(set(map(str, probs)))}, "
          f"min best leaves/m={F(num, den)}, attaining mask size={den}, S/m={s}")

def clique(q):
    edges = list(combinations(range(q), 2))
    trees = [([i for i, e in enumerate(edges) if v in e], F(1, q))
             for v in range(q)]
    screen(f"K{q}", q, edges, trees)

def ladder(k):
    edges = [(h*k+i, h*k+(i+1)%k) for h in range(2) for i in range(k)]
    edges += [(i, k+i) for i in range(k)]
    trees = []
    for h in range(2):
        for j in range(k):
            rail = [h*k+i for i in range(k) if i != j]
            trees.append((rail + list(range(2*k, 3*k)), F(1, 4*k)))
    for j in range(k):
        rails = [i for i in range(2*k) if i % k != j]
        for rung in range(k):
            trees.append((rails + [2*k+rung], F(1, 2*k*k)))
    screen(f"C{k} x K2", 2*k, edges, trees)

for q in range(3, 7):
    clique(q)
for k in range(3, 6):
    ladder(k)
```
