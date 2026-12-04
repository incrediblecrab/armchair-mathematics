```python
from collections import Counter
from functools import cache
from itertools import product
import networkx as nx

def path(g, a, b, length):
    p = [a, *range(len(g), len(g) + length - 1), b]
    nx.add_path(g, p)
    return p

H = nx.empty_graph(16)
nx.add_cycle(H, range(4))
faces = []
for i in range(2):
    w, x = i, i + 2
    a, b, y, c, d, z = range(4 + 6*i, 10 + 6*i)
    H.add_edges_from([(x,a),(x,b),(a,y),(b,y),(y,c),(y,d),(c,z),(d,z)])
    ab, cd, zw = path(H,a,b,11), path(H,c,d,11), path(H,z,w,7)
    faces += [[x]+ab, [y]+ab, [y]+cd, [z]+cd,
              [x,a,y,c]+zw+[(x-1)%4], [x,b,y,d]+zw+[(x+1)%4]]

def neighbors(g):
    return [sum(1 << u for u in g[v]) for v in range(len(g))]

hn = neighbors(H)
whole = (1 << len(H)) - 1

@cache
def alpha(s):
    if not s:
        return 0
    scan, best = s, -1
    while scan:
        b = scan & -scan
        scan ^= b
        n = s & hn[b.bit_length()-1]
        degree = n.bit_count()
        if degree <= 1:
            return 1 + alpha(s & ~(b | n))
        if degree > best:
            best, pivot, adjacent = degree, b, n
    return max(alpha(s ^ pivot), 1 + alpha(s & ~(pivot | adjacent)))

# Weight each vertex by the number of inserted disks containing it.
# Off-boundary weights are therefore one; wheel weights are counted separately.
masks = [m for m in range(1 << 13) if not (m & ((m << 1) | (m >> 12)))]
D = []
for F in faces:
    interior = whole ^ sum(1 << v for v in F)
    table = {}
    for m in masks:
        available = interior
        for j, v in enumerate(F):
            if (m >> j) & 1:
                available &= ~hn[v]
        table[m] = alpha(available)
    D.append(table)
disk_max = [max(m.bit_count() + d for m,d in table.items()) for table in D]
assert disk_max == [31]*12
print("Boundary masks per face; total exact conditional prices; disk maxima:",
      len(masks), sum(map(len,D)), Counter(disk_max))

wheel = nx.empty_graph(4)
sp = [path(wheel,0,i+1,4) for i in range(3)]
rim = [path(wheel,i+1,(i+1)%3+1,5) for i in range(3)]
WF = [sp[i]+rim[i][1:]+sp[(i+1)%3][-2:0:-1] for i in range(3)]
palette = [[31,1984,62,1921,124], [31,1888,155,1636,403],
           [31,1504,542,481,1550], [124,1922,124,1411,620,403],
           [403,1640,405,1610,433,1550], [1550,496,1547,372,1667,124]]
f = {}
for P, colors in zip(sp+rim,palette):
    for v, c in zip(P,colors):
        assert f.setdefault(v,c) == c
assert all(c.bit_count() == 5 for c in f.values())
assert all(not (f[u] & f[v]) for u,v in wheel.edges)

# For each alignment, record exactly which wheel color classes fail to
# attain the local upper bound of 31 after conditional maximization.
profiles = []
for F in WF:
    counts = Counter()
    for h, shift, sign in product(range(12),range(13),(-1,1)):
        deficient = 0
        for c in range(11):
            m = sum(1 << ((shift+sign*j)%13) for j,v in enumerate(F)
                    if f[v] & (1 << c))
            if m.bit_count() + D[h][m] < 31:
                deficient |= 1 << c
        counts[deficient] += 1
    profiles.append(counts)

tight = Counter()
for (a,na),(b,nb),(c,nc) in product(*(p.items() for p in profiles)):
    tight[11-(a|b|c).bit_count()] += na*nb*nc
assert sum(tight.values()) == 312**3 and min(tight) > 0
weights = Counter(v for F in WF for v in F)
distribution = Counter(weights.values())
distribution[1] += 3*(len(H)-13)
W = sum(w*n for w,n in distribution.items())
print("Number of wheel masks attaining 93 -> labeled triple count:", sorted(tight.items()))
print("Vertex weight -> multiplicity:", sorted(distribution.items()))
print("All triples, exact W, A, 5W-11A:", W, 93, 5*W-11*93)

# Independently maximize over EVERY wheel independent set on a mixed triple,
# using the same D tables for both the unit and the nonuniform objective.
rep = [(0,0,1),(7,4,-1),(10,9,1)]
G = wheel.copy()
inc = [[0,0,0] for _ in wheel]
for i,(h,shift,sign) in enumerate(rep):
    mapping = {}
    for j,v in enumerate(WF[i]):
        p = (shift+sign*j)%13
        mapping[faces[h][p]] = v
        inc[v][i] = 1 << p
    fresh = iter(range(len(G),len(G)+len(H)-13))
    for u in H:
        if u not in mapping:
            mapping[u] = next(fresh)
    G.add_edges_from((mapping[u],mapping[v]) for u,v in H.edges)

wn = neighbors(wheel)
opt = [0,0]
def price(s, n, a, b, c):
    if not s:
        off = D[rep[0][0]][a] + D[rep[1][0]][b] + D[rep[2][0]][c]
        opt[0] = max(opt[0], off+n)
        opt[1] = max(opt[1], off+a.bit_count()+b.bit_count()+c.bit_count())
        return 1
    bit = s & -s
    v = bit.bit_length()-1
    x,y,z = inc[v]
    return (price(s ^ bit,n,a,b,c) +
            price(s & ~(bit | wn[v]),n+1,a|x,b|y,c|z))

num = price((1 << len(wheel))-1,0,0,0,0)
cover = nx.Graph()
for u,v in G.edges:
    cover.add_edges_from([((u,0),(v,1)),((u,1),(v,0))])
og = min(nx.shortest_path_length(cover,(v,0),(v,1)) for v in G)
assert (len(G),G.number_of_edges(),nx.number_of_selfloops(G),og,opt[1]) == (190,222,0,13,93)
assert nx.check_planarity(G)[0]
print("Mixed triple:", rep, "wheel independent sets:", num,
      "exact maxima (unit, nonuniform):", opt, "global odd girth:", og)
```
