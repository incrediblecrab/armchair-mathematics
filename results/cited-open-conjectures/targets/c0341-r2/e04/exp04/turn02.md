```python
from itertools import product
from collections import Counter
import networkx as nx

# Disk positions 0..5 and 6..11 run along the two six-vertex paths
# exposed by deletion. The other central-square edge is chord (5,11).
def independent(s):
    return not any((s >> i & 1) and (s >> ((i+1)%12) & 1) for i in range(12)) and not (s >> 5 & s >> 11 & 1)

masks = [s for s in range(4096) if independent(s)]
def triple(i):
    return sum(1 << ((i+j)%12) for j in (-1,0,1))

# Outside each side of the rim: one twin z of rim vertex i (same two
# neighbors after removing the cap arm), and an arm between i and z.
# The arm optimum excludes its ports; adding a square adds two in every state.
def value3(s, i, j):
    return s.bit_count() + 4 + int(not s & triple(i)) + int(not s & triple(j))

perms = [[sum(1 << ((r+sign*i)%12) for i in range(12) if s >> i & 1)
          for s in masks] for sign,r in product((1,-1), range(12))]
for i,j in product((1,4),(7,10)):
    m = {s:value3(s,i,j) for s in masks}
    ms = [max(m[s]+m[p] for s,p in zip(masks,ps) if p in m) for ps in perms]
    print("rim twins", (i,j), "feasible masks", len(m), "disk max", max(m.values()),
          "base M:count", sorted(Counter(ms).items()))

# Give small, directly checkable coloring certificates: the rim union is
# C12 with at most two diameters, normalized to (0,6) and (d,d+6).
for d in range(4):
    for steps in product((1,-1), repeat=11):
        c = [0]
        for a in steps:
            c.append((c[-1]+a)%5)
        edges = [(i,(i+1)%12) for i in range(12)] + [(0,6),(d,d+6)]
        if all((c[x]-c[y])%5 in (1,4) for x,y in edges):
            print("diameter offset", d, "rim C5 coloring", "".join(map(str,c)))
            break
    else:
        raise AssertionError(("no C5 coloring", d))

# Does every C5 port assignment extend on arms of every length?
C = range(5)
E = {(x,y) for x,y in product(C,repeat=2) if (x-y)%5 in (1,4)}
walk = {(x,x) for x in C}
for n in range(1,6):
    walk = {(x,z) for x,y in walk for z in C if (y,z) in E}
    if n == 3:
        W3 = walk
R = walk
TR = {(x,y) for x,y in product(C,repeat=2)
      if any((y,d) in W3 and (p,q) in R and
             all((a,b) in E for a,b in product((x,d),(p,q)))
             for d,p,q in product(C,repeat=3))}
print("C5 cap relation and extended relation:", len(R), len(TR), R == TR)
assert len(R) == 25 and R == TR

# Odd-girth transfer independent of coloring. In the parity cover,
# truncate distances at 7 (7 stands for 'no walk of length <= 6').
# A fixed terminal matrix makes arm substitution invisible to any
# outside odd closed walk of length <= 6 that visits an outside vertex.
def signature(H,x,y):
    K = nx.Graph()
    K.add_edges_from(((u,b),(v,1-b)) for u,v in H.edges for b in (0,1))
    ports = [(v,b) for v in (x,y) for b in (0,1)]
    ds = dict(nx.all_pairs_shortest_path_length(K))
    mat = tuple(tuple(min(7,ds[a].get(b,7)) for b in ports) for a in ports)
    og = min(ds[v,0].get((v,1),float("inf")) for v in H)
    return mat,og

A = nx.path_graph(6)
B = A.copy()
B.add_edges_from(product((6,7),(0,5)))
nx.add_path(B,[7,8,9,10])
ma,ga = signature(A,0,5)
mb,gb = signature(B,6,10)
assert ma == mb and gb == 7
print("truncated parity matrix (x0,x1,y0,y1):", ma,
      "unchanged on extension; internal odd girths:", ga, gb)
```
