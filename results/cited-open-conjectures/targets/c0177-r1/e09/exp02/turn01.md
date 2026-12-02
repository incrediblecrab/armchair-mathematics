```python
from collections import Counter
from math import gcd
import networkx as nx

R = (1, 1, 2, 3)  # A, B, C, D
sheet = nx.Graph()
sheet.add_nodes_from(range(10))
nx.add_cycle(sheet, (0, 1, 2, 3, 4))
nx.add_cycle(sheet, (5, 7, 9, 6, 8))
sheet.add_edges_from((i, i + 5) for i in range(5))
sheet.remove_edges_from([(1, 0), (6, 9)])

def distances(g):
    return dict(nx.all_pairs_shortest_path_length(g))

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

d = distances(sheet)
states = []
def enumerate_states(s):
    u = len(s)
    if u == 10:
        states.append(s)
        return
    for c in range(4):
        if all(s[v] != c or d[u][v] > R[c] for v in range(u)):
            enumerate_states(s + (c,))
enumerate_states(())
n = len(states)

pair = nx.disjoint_union(sheet, sheet)
pair.add_edges_from([(1, 10), (6, 19)])
p = distances(pair)

def side_ok(s, offset):
    return all(s[u] != s[v] or p[offset + u][offset + v] > R[s[u]]
               for u in range(10) for v in range(u))

# Row and column indices both range over full labelled sheet colourings.
at = [[sum(1 << j for j, s in enumerate(states) if s[v] == c)
       for c in range(4)] for v in range(10)]
bad = [[0] * 4 for u in range(10)]
for u in range(10):
    for c in range(4):
        for v in range(10):
            if p[u][10 + v] <= R[c]:
                bad[u][c] |= at[v][c]
right_ok = sum(1 << j for j, s in enumerate(states) if side_ok(s, 10))
M = []
for s in states:
    row = right_ok if side_ok(s, 0) else 0
    for u, c in enumerate(s):
        row &= ~bad[u][c]
    M.append(row)

T = nx.DiGraph()
T.add_nodes_from(range(n))
T.add_edges_from((u, v) for u, row in enumerate(M) for v in bits(row))
summary = Counter()
for part in nx.strongly_connected_components(T):
    comp = T.subgraph(part)
    level = nx.single_source_shortest_path_length(comp, min(part))
    period = 0
    for u, v in comp.edges:
        period = gcd(period, level[u] + 1 - level[v])
    summary[len(part), period] += 1
print("states, transitions:", n, T.number_of_edges())
print("SCC (size, period): multiplicity (0 = acyclic):", sorted(summary.items()))

I = [1 << i for i in range(n)]
def multiply(A, B):
    cache = {}
    for mask in set(A):
        out = 0
        for j in bits(mask):
            out |= B[j]
        cache[mask] = out
    return [cache[mask] for mask in A]

def diag_count(A):
    return sum(bool(mask & (1 << i)) for i, mask in enumerate(A))

P = [I]
for length in range(1, 13):
    P.append(multiply(P[-1], M))
print("nonzero diagonal entries at lengths 1..12:", [diag_count(a) for a in P[1:]])

def power(k):
    acc, base = I, M
    while k:
        if k & 1:
            acc = multiply(acc, base)
        k >>= 1
        if k:
            base = multiply(base, base)
    return acc
print("nonzero diagonal entries at prime k=1000003:", diag_count(power(1000003)))

def walk(root, length):
    u = root
    result = []
    for remaining in range(length, 0, -1):
        result.append(u)
        u = next(v for v in bits(M[u]) if P[remaining - 1][v] & (1 << root))
    assert u == root
    return result

def words(w):
    return ["".join("ABCD"[c] for c in states[i]) for i in w]

def verify_ring(w):
    k = len(w)
    g = nx.Graph()
    for i in range(k):
        a, b = 10 * i, 10 * ((i + 1) % k)
        g.add_edges_from((a + u, a + v) for u, v in sheet.edges)
        g.add_edges_from([(a + 1, b), (a + 6, b + 9)])
    assert nx.is_connected(g) and all(t == 3 for _, t in g.degree)
    ds = distances(g)
    colour = sum((states[j] for j in w), ())
    groups = [[v for v, t in enumerate(colour) if t == c] for c in range(4)]
    mins = [min((ds[u][v] for u in vs for v in vs if u < v), default=None)
            for vs in groups]
    assert all(m is None or m > r for m, r in zip(mins, R))
    return list(map(len, groups)), mins

# Closed walks based at the same actual state can be concatenated.
anchor = next(((i, t) for t in (3, 5, 7, 9, 11) for i in range(n)
               if P[2][i] & P[t][i] & (1 << i)), None)
if anchor is not None:
    i, t = anchor
    a, b = walk(i, 2), walk(i, t)
    print("common-root blocks (length 2, length %d):" % t, words(a), words(b))
    print("direct ring BFS (class sizes, minimum distances):", verify_ring(a), verify_ring(b))
    if t <= 7:
        w = b + a * ((7 - t) // 2)
        print("k=7 concatenation:", words(w), verify_ring(w))
elif diag_count(P[7]):
    i = next(i for i in range(n) if P[7][i] & (1 << i))
    w = walk(i, 7)
    print("k=7 witness:", words(w), verify_ring(w))
```
