```python
from itertools import combinations, product
from collections import Counter
import networkx as nx

def edge(u, v):
    return min(u, v), max(u, v)

# Project the unrestricted Petersen four-stub relation, before specifying
# any host colors. Each row represents a Cartesian product of stub domains.
P = nx.petersen_graph()
P.remove_nodes_from([0, 1])
R = (4, 5, 2, 6)
S = tuple(edge(r, l) for r, l in zip(R, range(10, 14)))
P.add_edges_from(S)
L = nx.line_graph(P)
dist = {(edge(*e), edge(*f)): d for e, row in nx.all_pairs_shortest_path_length(L)
        for f, d in row.items()}
assert all(dist[e, f] >= 3 for e, f in combinations(S, 2))
I = sorted({edge(*e) for e in P.edges} - set(S))
I.sort(key=lambda e: -sum(dist[e, f] <= 2 for f in I + list(S)))
E = I + list(S)
N = len(I)
succ = [[(j, 63 if dist[e, f] == 1 else 60)
         for j, f in enumerate(E) if j > i and dist[e, f] <= 2]
        for i, e in enumerate(I)]
at = [[j for j, e in enumerate(I) if r in e] for r in R]
assert all(len(a) == 2 for a in at)
W = [0] * N
rows = Counter()

def visit(i, dom):
    if i == N:
        if all(dom[N:]):
            inc = tuple((W[a] | W[b]) & 60 for a, b in at)
            rows[inc, tuple(dom[N:])] += 1
        return
    rest = dom[i]
    while rest:
        bit = rest & -rest
        rest -= bit
        new = dom.copy()
        for j, mask in succ[i]:
            new[j] &= ~(bit & mask)
        W[i] = bit
        visit(i + 1, new)

visit(0, [63] * len(E))
def volume(box):
    a, b, c, d = (m.bit_count() for m in box)
    return a*b*c*d
print("unrestricted Petersen relation: signature boxes, extendible internal colorings,"
      " full six-color fragment colorings:", len(rows), sum(rows.values()),
      sum(n*volume(B) for (_, B), n in rows.items()), flush=True)

# For an exceptional colored host, all four roots have only induced colors
# on internal edges. Two roots in its cut fragment cannot be adjacent:
# a connecting edge needs a shared induced color, but no second one can
# be shared across that edge. The possible intersections here have size 0 or 2.
D = (12, 48, 48, 12)
assert all((a & b).bit_count() != 1 for a, b in combinations(D, 2))

# Consequently the exact relation of the four host stubs for ANY fixed such
# exterior is also a box. Both ordinary colors are free. The allowed induced
# colors are precisely those not visible within line distance 2, hence some
# subset of the complement of D[i]. Include every visibility choice, even
# ones that might not be realizable on the 44- or 48-vertex bases.
domains = [[3 | m for m in range(0, 64, 4) if not m & d] for d in D]
hostboxes = list(product(*domains))
assert len(hostboxes) == 256
tables = {}
for order in ((0, 2, 1, 3), (0, 3, 1, 2)):
    F = Counter()
    for (inc, B), n in rows.items():
        if any(inc[j] & d for j, d in zip(order, D)):
            continue
        F[tuple(B[j] for j in order)] += n
    def compatible(A):
        return sum(n*volume(tuple(a & b for a, b in zip(A, B))) for B, n in F.items())
    T = {A: compatible(A) for A in hostboxes}
    tables[order] = T
    assert min(T.values()) > 0
    print("order", tuple(R[j] for j in order), "host visibility boxes tested", len(T),
          "empty intersections", sum(v == 0 for v in T.values()),
          "min/max complete joined extensions of fixed host interior",
          (min(T.values()), max(T.values())),
          "#boxes attaining min/max", (sum(v == min(T.values()) for v in T.values()),
                                         sum(v == max(T.values()) for v in T.values())),
          "#distinct counts", len(set(T.values())), flush=True)

G = nx.Graph()
for o, n in ((0,15),(15,11),(26,11),(37,11)):
    G.add_edges_from((o+i, o+(i+1)%n) for i in range(n))
G.add_edges_from([(0,3),(5,8),(10,13),(4,9),(14,25),(36,47)])
for h in range(3):
    o = 15+11*h
    G.add_edges_from([(1+5*h,o+2),(2+5*h,o+7)] +
                     [(o+a,o+b) for a,b in [(1,8),(0,5),(3,9),(4,6)]])
W0 = dict(zip(sorted(edge(*e) for e in G.edges),
              map(int, "023450151432150410123510052410310413020104310210312010102431021031201510"),
              strict=True))
hr = (0,1,4,5)
for e in ((0,1),(4,5)):
    G.remove_edge(*e)
    del W0[e]
HS = tuple(edge(r, 48+i) for i,r in enumerate(hr))
G.add_edges_from(HS)
LH = nx.line_graph(G)
hd = {(edge(*e),edge(*f)):d for e,row in nx.all_pairs_shortest_path_length(LH)
      for f,d in row.items()}
assert all(hd[e,f] >= 3 for e,f in combinations(HS,2))
A = tuple(sum(1 << c for c in range(6)
              if all(c != k or hd[s,e] > (1 if c < 2 else 2) for e,k in W0.items()))
          for s in HS)
print("actual exceptional 48-base host stub domains:",
      [tuple(c for c in range(6) if a & (1<<c)) for a in A],
      "exact extension counts for the two bad pairings:",
      [T[A] for T in tables.values()])
```
