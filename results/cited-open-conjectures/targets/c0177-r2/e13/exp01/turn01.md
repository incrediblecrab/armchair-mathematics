```python
from itertools import combinations, product
from collections import Counter
import networkx as nx
import numpy as np

V = tuple("".join(p) for p in combinations("12345", 2))
x, y = "12", "34"
P = nx.Graph()
P.add_nodes_from(V)
P.add_edges_from((u, v) for u, v in combinations(V, 2) if set(u).isdisjoint(v))
L = P.copy()
L.remove_edge(x, y)
d = dict(nx.all_pairs_shortest_path_length(L))
subs = [frozenset(s) for n in range(11) for s in combinations(V, n)]
pack = {r: [s for s in subs if all(d[u][v] > r for u, v in combinations(s, 2))]
        for r in (2, 3)}

def rem(G, s):
    return G.subgraph(set(V) - s)

octs = [s for s in subs if nx.is_bipartite(rem(L, s))]
print("tau(P), tau(L), d_L(x,y):",
      min(len(s) for s in subs if nx.is_bipartite(rem(P, s))),
      min(map(len, octs)), d[x][y])
print("eligible A and B by size:", [dict(sorted(Counter(map(len, pack[r])).items()))
                                    for r in (2, 3)])
print("minimum residual OCT without B:", min(len(s-a) for s in octs for a in pack[2]))
pairs = sorted(tuple(sorted(s)) for s in octs if len(s) == 2)
print("all two-hit transversals:", pairs)
print("port distances after each two-hit deletion:",
      [nx.shortest_path_length(rem(L, set(s)), x, y)
       if x not in s and y not in s and nx.has_path(rem(L, set(s)), x, y) else None
       for s in pairs])

# Enumerate each labelled local colouring, including independent low-colour flips.
states = []
for a, b in product(pack[2], pack[3]):
    if a & b or (a | b) not in octs:
        continue
    H = rem(L, a | b)
    low = nx.bipartite.color(H)
    comps = list(nx.connected_components(H))
    for flips in product((0, 1), repeat=len(comps)):
        c = dict.fromkeys(a, 2) | dict.fromkeys(b, 3)
        for comp, flip in zip(comps, flips):
            c.update((u, low[u] ^ flip) for u in comp)
        states.append(tuple(c[u] for u in V))
states.sort()
print("local labelled states by (|A|,|B|):",
      dict(sorted(Counter((s.count(2), s.count(3)) for s in states).items())))

ix, iy = V.index(x), V.index(y)
def boundary(s, port):
    return tuple(min((d[port][u] for u, c in zip(V, s) if c == r), default=10)
                 for r in (2, 3))

# A short simple path cannot cross two seams: that requires traversing x to y
# inside a block. Thus one-seam tests suffice, including both seams when k=2.
def seam(s, t):
    if s[iy] == t[ix] and s[iy] < 2:
        return False
    return all(a + 1 + b > r for r, a, b in
               zip((2, 3), boundary(s, y), boundary(t, x)))

T = np.array([[int(seam(s, t)) for t in states] for s in states], dtype=object)
hits = [s.count(2) + s.count(3) for s in states]
T2 = T * np.array([h == 2 for h in hits], dtype=object)[:, None]
T3 = T * np.array([h == 3 for h in hits], dtype=object)[:, None]

reg = tuple(2 if u == "13" else 3 if u == "14" else int("5" in u) for u in V)
exc = min(s for s in states if s[iy] == 0
          and {u for u, c in zip(V, s) if c == 2} == {"12", "15"}
          and {u for u, c in zip(V, s) if c == 3} == {"13"})
assert reg in states
print("vertex order, regular and exceptional words:",
      V, "".join(map(str, reg)), "".join(map(str, exc)))

def ring(k):
    G = nx.Graph()
    for i in range(k):
        G.add_edges_from(((i, u), (i, v)) for u, v in L.edges())
        G.add_edge((i, y), ((i + 1) % k, x))
    assert nx.is_connected(G) and all(t == 3 for _, t in G.degree())
    return G

def constraints(G):
    return [(u, v, dist) for u, row in nx.all_pairs_shortest_path_length(G, cutoff=3)
            for v, dist in row.items() if u < v]

def valid(words, checks):
    return all(words[i][V.index(u)] != words[j][V.index(v)]
               or dist > (1, 1, 2, 3)[words[i][V.index(u)]]
               for (i, u), (j, v), dist in checks)

checks2 = constraints(ring(2))
assert all(valid((s, t), checks2) == bool(T[i, j] and T[j, i])
           for i, s in enumerate(states) for j, t in enumerate(states))

print("k | all labelled ring colourings | exactly 2k hits | exactly 2k+1 hits | witness (A,B)")
power = power2 = np.eye(len(states), dtype=object)
for k in range(1, 13):
    one_extra = k * np.trace(T3 @ power2)
    power, power2 = power @ T, power2 @ T2
    if k < 2:
        continue
    words = [exc if k % 2 and i == 0 else
             tuple(c ^ (i % 2) if c < 2 else c for c in reg) for i in range(k)]
    assert valid(words, constraints(ring(k)))
    print(k, np.trace(power), np.trace(power2), one_extra,
          tuple(sum(w.count(r) for w in words) for r in (2, 3)), sep=" | ")
```
