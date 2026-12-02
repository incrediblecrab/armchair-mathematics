```python
from itertools import product, combinations
from collections import Counter
import networkx as nx

# Pole vertices 0..5 are x_i; 6..8 are p_i.
P = [(i, (i+1) % 6) for i in range(6)]
P += [(6+j, j+offset) for j in range(3) for offset in (0, 3)]

# Exhaust ordinary bipartitions with at most two deletions, without
# imposing any packing restrictions on deleted vertices.
costs, ports, masks = Counter(), Counter(), set()
for z in product(range(3), repeat=9):  # 0,1 = low colours; 2 = deleted
    n = z.count(2)
    if n > 2 or any(z[u] == z[v] != 2 for u, v in P):
        continue
    costs[n] += 1
    ports[z[6:]] += 1
    masks.add(tuple(i for i, c in enumerate(z) if c == 2))
print("Pole: low assignments by deletion cost <=2:", sorted(costs.items()))
print("Feasible deletion masks:", sorted(masks))
print("Ordered port profiles with multiplicities:", sorted(ports.items()))
assert set(costs) == {2}
assert set(ports) == set(product(range(2), repeat=3)) - {(0,0,0), (1,1,1)}

L = (1,2,3)
lines = sorted(t for t in combinations(range(1,8), 3)
               if t[0] ^ t[1] == t[2] and t != L)
assert len(lines) == 6 and all(t[0] <= 3 < t[1] for t in lines)
cheap = Counter()
for b in product(range(2), repeat=7):
    if all(tuple(1-b[p-1] for p in line) in ports for line in lines):
        cheap[b[:3]] += 1
print("12-deletion block: terminal profiles and point-assignment counts:",
      sorted(cheap.items()))
# Block d uses its terminal e+1 for the internal join to block e.
tri = sum(all(bs[d][e] != bs[e][d] for d,e in combinations(range(3),2))
          for bs in product(cheap, repeat=3))
print("Compatible triples of 12-deletion profiles on a replacing triangle:", tri)
assert tri == 0

def instance(k):
    G = nx.Graph()
    col = {}
    def block(i,r,d):
        return 61*(6*i + 3*r + d)
    for i,r,d in product(range(k), range(2), range(3)):
        # d=0 backward, 1 forward, 2 rung. Give the rung block the
        # row's cut colour, leaving just its join to d=r uncut.
        a = block(i,r,d)
        s = r if d == 2 else d
        for p in range(1,8):
            col[a+p-1] = (2 if d == 2 and p == r+1 else
                          s if p <= 3 else 1-s)
        for h,line in enumerate(lines):
            o = a+7+9*h
            z = (s,2,1-s,s,3,1-s, 1-s,s,s)
            col.update((o+j,c) for j,c in enumerate(z))
            G.add_edges_from((o+u,o+v) for u,v in P)
            G.add_edges_from((o+6+j,a+p-1) for j,p in enumerate(line))
    for i in range(k):
        for r in range(2):
            for d,e in combinations(range(3),2):
                G.add_edge(block(i,r,d)+e, block(i,r,e)+d)
            G.add_edge(block(i,r,1)+1, block((i+1)%k,r,0))
        G.add_edge(block(i,0,2)+2, block(i,1,2)+2)
    assert set(G) == set(col) and len(G) == 366*k
    assert nx.is_connected(G) and all(t == 3 for _,t in G.degree())
    return G, col

print("k | vertices | edges | A B C D | minimum same-colour distances "
      "(5 means >=5) | forbidden pairs")
for k in (3,4,5,8,17):
    G, col = instance(k)
    counts = tuple(Counter(col.values())[i] for i in range(4))
    nearest = [5]*4
    bad = [0]*4
    for v,c in col.items():
        for w,dist in nx.single_source_shortest_path_length(G,v,cutoff=4).items():
            if w > v and col[w] == c:
                nearest[c] = min(nearest[c], dist)
                if dist <= (1,1,2,3)[c]:
                    bad[c] += 1
    print(k, len(G), G.number_of_edges(), counts, tuple(nearest), tuple(bad))
    assert counts[2:] == (38*k,36*k) and not any(bad)
```
