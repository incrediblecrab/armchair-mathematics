```python
from fractions import Fraction
from itertools import combinations_with_replacement
from collections import Counter
import networkx as nx
import sympy as sp

# Two binary branches of height 2. For k=1 join their roots by an edge.
# For k=2 attach both roots and a fixed two-edge path to a midpoint vertex.
words = ("", "0", "1", "00", "01", "10", "11")
branches = []
for mask in range(1, 1 << len(words)):
    A = frozenset(w for i, w in enumerate(words) if mask >> i & 1)
    if "" in A and all(w[:-1] in A for w in A if w):
        branches.append(A)

def ambient(k):
    G = nx.Graph()
    for side in (0, 1):
        for w in words[1:]:
            G.add_edge((side, w[:-1]), (side, w))
    F = [] if k == 1 else [(2, ""), (2, "p"), (2, "pp")]
    if k == 1:
        G.add_edge((0, ""), (1, ""))
    else:
        nx.add_path(G, [(0, ""), F[0], (1, "")])
        nx.add_path(G, F)
    return G, F

def occupied(A, B, F):
    return [(0, w) for w in sorted(A)] + [(1, w) for w in sorted(B)] + F

def distance_matrix(vertices, d):
    return [[d[x][y] for y in vertices] for x in vertices]

def powers(D):
    x = [1] * len(D)
    while True:
        y = [sum(a*b for a, b in zip(row, x)) for row in D]
        r = [Fraction(a, b) for a, b in zip(y, x)]
        yield min(r), max(r)
        x = y

z = sp.symbols("z", positive=True)
sample = (frozenset(("", "0", "00", "1")), frozenset(("", "0", "01")))
print("Nonempty rooted branches:", len(branches))

for k in (1, 2):
    G, F = ambient(k)
    d = dict(nx.all_pairs_shortest_path_length(G))
    counts, steps = Counter(), Counter()
    for A, B in combinations_with_replacement(branches, 2):
        V = occupied(A, B, F)
        P = occupied(A | B, A & B, F)
        if A <= B or B <= A:
            swap = A < B
            image = [(1-i, w) if swap and i < 2 else (i, w) for i, w in V]
            assert set(image) == set(P)
            assert distance_matrix(image, d) == distance_matrix(V, d)
            counts["exact isometry"] += 1
            continue
        for j, ((lo, hi), (lp, up)) in enumerate(zip(
                powers(distance_matrix(V, d)), powers(distance_matrix(P, d)))):
            if up < lo or hi < lp or j == 64:
                outcome = ("strict decrease" if up < lo else
                           "COUNTEREXAMPLE to polarization" if hi < lp else "unresolved")
                counts[outcome] += 1
                steps[j] += 1
                if outcome != "strict decrease" or {A, B} == set(sample):
                    print("k =", k, "A,B =", sorted(A), sorted(B), outcome,
                          "j =", j, "polarized interval =", (str(lp), str(up)),
                          "original interval =", (str(lo), str(hi)))
                break
    print("k =", k, "outcomes:", dict(counts), "first separating j:", dict(sorted(steps.items())))

    # Independently compute the change in two effective entries by eliminating
    # the actual common distance block, symbolically for arbitrary z.
    J, S = ["", "0"], ["00", "01", "1"]
    common = occupied(J, J, F)
    R = (z * sp.eye(len(common)) - sp.Matrix(distance_matrix(common, d))).inv()
    def col(v):
        return sp.Matrix([d[u][v] for u in common])
    def H(X, Y):
        return sp.Matrix([[d[0, s][1, t] - d[0, s][0, t] for t in Y] for s in X])
    K = H(S, S) - H(S, J) * (z * sp.eye(len(J)) + H(J, J)).inv() * H(J, S)
    t = "01"
    for s in ("00", "1"):
        u, v, vr = (0, s), (0, t), (1, t)
        change = d[u][vr] - d[u][v] + (col(u).T * R * (col(vr) - col(v)))[0]
        assert sp.cancel(change - K[S.index(s), S.index(t)]) == 0
        print("k =", k, "effective mixed-minus-polarized entry", (s, t), "=", sp.factor(change))
```
