```python
from collections import Counter
from fractions import Fraction as R
from functools import cache
import networkx as nx
import sympy as sp

N, DELTA, SCALE = 63, 8, 10**12
leaf = (1, ())

def star_tree(counts):
    branches = [(k + 1, (leaf,) * k) for k in counts]
    return (1 + sum(b[0] for b in branches), tuple(sorted(branches)))

C = star_tree([7]*7 + [5])
S = star_tree([7]*6 + [6]*2)  # A rival, used only to set a safe pruning cutoff.

def graph(shape):
    G = nx.Graph()
    def add(t, parent=None):
        v = len(G)
        G.add_node(v)
        if parent is not None:
            G.add_edge(parent, v)
        for child in t[1]:
            add(child, v)
    add(shape)
    assert len(G) == N and nx.is_tree(G)
    return G

def distance_matrix(G):
    rows = dict(nx.all_pairs_shortest_path_length(G))
    return [[rows[i][j] for j in range(N)] for i in range(N)]

def quotient(shape):
    G = graph(shape)
    D = distance_matrix(G)
    cells = [[0]]
    for degree in sorted({G.degree[v] for v in G[0]}, reverse=True):
        parents = [v for v in G[0] if G.degree[v] == degree]
        cells += [parents, [u for v in parents for u in G[v] if u != 0]]
    Q = []
    for A in cells:
        rows = {tuple(sum(D[i][j] for j in B) for B in cells) for i in A}
        assert len(rows) == 1
        Q.append(list(rows.pop()))
    return Q, [len(A) for A in cells]

def ceildiv(a, b):
    return -((-a)//b)

def box(M):
    def mul(x):
        return [sum(a*b for a, b in zip(row, x)) for row in M]
    x = [1]*len(M)
    for _ in range(40):
        x = mul(x)
    y = mul(x)
    return (min(SCALE*a//b for a, b in zip(y, x)),
            max(ceildiv(SCALE*a, b) for a, b in zip(y, x)))

Q, sizes = quotient(C)
cl, ch = box(Q)
sl, sh = box(quotient(S)[0])
z = sp.Symbol("z")
P = sp.Matrix(Q).charpoly(z).as_poly()
assert P.count_roots(sp.Rational(cl, SCALE), sp.Rational(ch, SCALE)) == 1
assert ch < sl
print("C quotient cell sizes and rows:", sizes, Q)
print("C quotient polynomial:", P.as_expr())
print("C, split rival: isolating/bounding interval endpoints over", SCALE,
      (cl, ch), (sl, sh), flush=True)

# For an edge pointing away from the centroid, m is its descendant count.
# Its contribution to the unordered sum of pairwise distances is m*(63-m).
# A discarded tree has rho >= 2*W/63 > sh/SCALE > rho(C).
limit = N*sh//(2*SCALE)
INF = 10**9

@cache
def branch_min(m):
    return m*(N-m) + min(forest_min(k, m-1, 1)
                           for k in range(min(7, m-1)+1))

@cache
def forest_min(k, m, lo):
    if k == 0:
        return 0 if m == 0 else INF
    if not k*lo <= m <= 31*k:
        return INF
    return min((branch_min(j) + forest_min(k-1, m-j, j)
                for j in range(max(lo, m-31*(k-1)), min(31, m//k)+1)),
               default=INF)

# Each shape is a witness pointer (size, sorted tuple of child shapes).
# The Boolean records an actual degree-8 vertex, including the parent edge
# at branch roots. Sorting loses only permutations of identical-size siblings.
@cache
def branches(m, budget):
    edge = m*(N-m)
    out = []
    for k in range(min(7, m-1)+1):
        for children, w, eight in forests(k, m-1, 1, budget-edge):
            out.append(((m, children), edge+w, eight or k == 7))
    return tuple(out)

def forests(k, m, lo, budget):
    if forest_min(k, m, lo) > budget:
        return
    if not k:
        yield (), 0, False
        return
    for j in range(max(lo, m-31*(k-1)), min(31, m//k)+1):
        tail_lb = forest_min(k-1, m-j, j)
        if branch_min(j) + tail_lb > budget:
            continue
        for a, w, eight in branches(j, budget-tail_lb):
            for tail, v, eight2 in forests(k-1, m-j, j, budget-w):
                if not tail or a <= tail[0]:
                    yield (a,) + tail, w+v, eight or eight2

# Eliminate each branch in 2*tau'x - x'(L+tI)x. Its message to
# parent coordinate y is alpha*y^2 + 2*beta*y + gamma.
@cache
def message(shape, t, root=False):
    kids = shape[1]
    d = len(kids) + int(not root)
    A, B, K = d+t, R(2-d), R(0)
    for child in kids:
        alpha, beta, gamma = message(child, t)
        A -= alpha
        B += beta
        K += gamma
    assert A > 0
    return 1/A, B/A, K+B*B/A

tC, tS = R(2*SCALE, ch), R(2*SCALE, sh)
survivors = {}
for k in range(2, 9):
    for kids, w, eight in forests(k, N-1, 1, limit):
        if eight or k == 8:
            shape = (N, kids)
            assert shape not in survivors
            survivors[shape] = w

assert C in survivors and S in survivors
print("W cutoff, survivors, W histogram:", limit, len(survivors),
      sorted(Counter(survivors.values()).items()))
upper = {}
for shape, w in survivors.items():
    G = graph(shape)
    assert max(dict(G.degree()).values()) == 8
    D = distance_matrix(G)
    assert sum(map(sum, D)) == 2*w
    if shape != C:
        upper[shape] = message(shape, tC, True)[2]
        if upper[shape] >= 62:
            bounds = box(D)
            print("Not excluded by F at rational endpoint:", bounds,
                  "edges:", sorted(G.edges()), flush=True)
            if bounds[1] < cl:
                print("CERTIFIED COUNTEREXAMPLE", flush=True)

top = max(upper, key=upper.get)
v = upper[top]
print("Largest survivor rival F(2/(ch/SCALE)):",
      v, "outward upper numerator over", SCALE, ceildiv(v.numerator*SCALE, v.denominator))
print("Attainer is split rival:", top == S)
print("Every surviving rival strictly below 62 at that endpoint:",
      all(f < 62 for f in upper.values()))
print("Survivors other than C and split not proved above split upper radius:",
      sum(message(a, tS, True)[2] >= 62 for a in survivors if a not in (C, S)))
print("Split minus C radius gap endpoints over", SCALE, (sl-ch, sh-cl))
```
