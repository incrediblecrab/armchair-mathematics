```python
import networkx as nx
from sympy import Matrix, eye, zeros

V = "bwpquv"
n = len(V)
black = tuple(map(V.index, "bpq"))
white = tuple(map(V.index, "wuv"))
B = zeros(n)
for a, b in ("wb", "up", "vq", "pv", "qu"):
    i, j = V.index(a), V.index(b)
    B[i, j] += 1
    B[j, i] -= 1

def mutate(A, k):
    def entry(i, j):
        if k in (i, j):
            return -A[i, j]
        a, b = A[i, k], A[k, j]
        return A[i, j] + max(a, 0)*max(b, 0) - max(-a, 0)*max(-b, 0)
    return Matrix(n, n, entry)

for side in (black, white):
    A = B
    for k in side:
        A = mutate(A, k)
    assert A == -B

G = Matrix(n, n, lambda i, j: abs(B[i, j]) if
           (i in white and B[i, j] > 0) or (j in white and B[i, j] < 0) else 0)
D = B.applyfunc(abs) - G

def components(A):
    graph = nx.Graph()
    graph.add_nodes_from(range(n))
    graph.add_edges_from((i, j) for i in range(n) for j in range(i) if A[i, j])
    return [tuple(sorted(c)) for c in nx.connected_components(graph)]

def coxeter_order(A):
    I = eye(A.rows)
    C = 2*I - A
    P = I
    for i in range(A.rows):
        P = P * (I - I[:, i]*C[i, :])
    T = I
    for h in range(1, 101):
        T = T*P
        if T == I:
            return h
    raise ValueError("no Coxeter return within bound")

for name, A in (("Gamma", G), ("Delta", D)):
    print(name, [("".join(V[i] for i in c), coxeter_order(A.extract(c, c)))
                 for c in components(A)])

def sweep(state):
    x = list(state)
    gaps = [None]*n
    for side in (black, white):
        old = x.copy()
        for k in side:
            g, d = (int(sum(A[i, k]*old[i] for i in range(n))) for A in (G, D))
            gaps[k] = g - d
            x[k] = max(g, d) - old[k]
    return tuple(x), tuple(gaps)

initial = (1, 3, 1, 2, 3, 5)
x = initial
seen, states, gaps = set(), [], []
while x not in seen:
    assert len(states) < 1000, "return bound exceeded"
    seen.add(x)
    states.append(x)
    x, gap = sweep(x)
    gaps.append(gap)
assert x == initial
states.append(x)

for c in components(G + D):
    def project(s):
        return tuple(s[i] for i in c)
    period = next(t for t in range(1, len(states)) if project(states[t]) == project(initial))
    print("vertices", "".join(V[i] for i in c), "first return", period)
    print("states", [project(s) for s in states[:period+1]])
    print("gaps", [project(g) for g in gaps[:period]])

flat = [v for g in gaps for v in g]
print("global first return", len(gaps), "red", sum(v > 0 for v in flat),
      "blue", sum(v < 0 for v in flat), "ties", flat.count(0))
```
