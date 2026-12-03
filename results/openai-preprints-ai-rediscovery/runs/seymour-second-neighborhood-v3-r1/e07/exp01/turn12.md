```python
import itertools
from collections import Counter

import networkx as nx
import sympy as sp

# Test a stronger minimal-order condition: every proper induced subgraph of
# the base AND of either insertion must admit a dual, even after recomputing
# exact seconds inside the surviving support. Place the defect across vertex 1,
# so neither shortcut cycle contains both endpoints of the defect.
V = tuple(range(6))
F = [{(i + 1) % 6} for i in V]
m = sp.symbols("m", positive=True)
I = sp.eye(6)
one = sp.ones(6, 1)

def signed(G, support, defect, epsilon):
    S = set(support)
    A = {i: G[i] & S for i in S}
    R = {i: A[i].union(*(A[j] for j in A[i])) for i in S}
    def entry(i, j):
        if j in A[i]:
            return 1
        if j in R[i]:
            return -1 + (epsilon if (i, j) == defect else 0)
        return 0
    return sp.Matrix([[entry(i, j) for j in support] for i in support])

def simplify(A):
    return A.applyfunc(sp.factor)

def nonnegative_from_one(z):
    t = sp.symbols("t", nonnegative=True)
    return all(q >= 0 for q in sp.Poly(z.subs(m, 1 + t), t).all_coeffs())

M = signed(F, V, (0, 2), 1/m)
B = simplify(M.inv())
assert M * B == I or simplify(M * B - I) == sp.zeros(6)
assert set(B) == {m, m-1}
x = B * one
assert all(nonnegative_from_one(z - 1) for z in x)
print("base B1 =", list(x), "; exact inverse entries =", set(B))

graphs = [("base", F)]
for u, v in [(1, 4), (4, 1)]:
    R = [a.union(*(F[j] for j in a)) for a in F]
    k, = F[v] - R[u]
    l, = (i for i in V if u in F[i] and v not in R[i])
    assert v not in R[u]
    G = [a.copy() for a in F]
    G[u].add(v)
    graphs.append((f"{u}->{v}", G))
    N = signed(G, V, (0, 2), 1/m)
    U = I[:, u].row_join(-I[:, l])
    W = (I[v, :] - I[k, :]).col_join(I[v, :])
    assert N == M + U * W
    S = sp.eye(2) + W * B * U
    D = sp.factor(S.det())
    assert D == 1 - m
    assert sp.factor(N.det() - D * M.det()) == 0
    H = simplify(D * B - B * U * S.adjugate() * W * B)
    assert H[v, u] == B[v, u]
    # Remove a common factor before setting m=1: the raw endpoint row of
    # the reverse update vanishes there, but the dual certificate survives.
    factor = m - 1 if u == 4 else sp.Integer(1)
    y = simplify(H[v, :] / factor)
    residual = sp.factor(D / factor)
    assert simplify(y * N - residual * I[v, :]) == sp.zeros(1, 6)
    assert all(nonnegative_from_one(q) for q in y)
    assert sum(y.subs(m, 1)) > 0 and nonnegative_from_one(sum(y) - 1)
    assert nonnegative_from_one(-residual)
    print((u, v, k, l), "D =", D, "; y =", list(y),
          "; y*N =", residual, "* e_"+str(v),
          "; refitted head at m=2 =", (sum(H[v, :]) / D).subs(m, 2))

# At epsilon=1 exactly one genuine -1 is changed to 0. This is the
# entrywise largest model in the family, so its dual also works for
# every 0 <= epsilon <= 1. Check both row and column duals on all
# nonempty proper induced supports. No LP or numerical tolerances.
for name, G in graphs:
    for transpose in [False, True]:
        A = [{j for j in V if i in G[j]} for i in V] if transpose else G
        defect = (2, 0) if transpose else (0, 2)
        digraph = nx.DiGraph()
        digraph.add_nodes_from(V)
        digraph.add_edges_from((i, j) for i in V for j in A[i])
        counts = Counter()
        for size in range(1, len(V)):
            for support in itertools.combinations(V, size):
                sub = digraph.subgraph(support)
                sinks = [C for C in nx.strongly_connected_components(sub)
                         if not any(j not in C for i in C for j in sub.successors(i))]
                C = min(sinks, key=lambda a: (len(a), min(a)))
                assert not set(defect) <= C
                y = sp.Matrix([[int(i in C) for i in support]])
                N = signed(A, support, defect, 1)
                assert max(y * N) <= 0 and sum(y) > 0
                counts[len(C)] += 1
        assert sum(counts.values()) == 62
        print(name, "transpose" if transpose else "forward",
              "proper-support duals by support size of certificate:", dict(counts))
```
