```python
from itertools import combinations
from collections import defaultdict, Counter
from math import prod
import networkx as nx

def edge(u, v):
    return min(u, v), max(u, v)

n = 38
rim = list(range(n))
G = nx.cycle_graph(n)
faces = []
for side in (0, 1):
    polygons = [rim[:]]
    for i in (1, 2, 3):
        x = (-i + side) % n
        y = (x + 9*i + 1) % n
        G.add_edge(x, y)
        p, = [p for p in polygons if x in p and y in p]
        polygons.remove(p)
        a, b = sorted((p.index(x), p.index(y)))
        polygons.extend((p[a:b+1], p[b:] + p[:a+1]))
    faces.extend(polygons if not side else [p[::-1] for p in polygons])

def canonical(p):
    return min(tuple(a[i:] + a[:i]) for a in (p, p[::-1]) for i in range(len(p)))

faces.sort(key=canonical)
def boundary(p):
    return [edge(x, y) for x, y in zip(p, p[1:] + p[:1])]

owners = defaultdict(list)
for i, p in enumerate(faces):
    for e in boundary(p):
        owners[e].append(i)
assert set(owners) == {edge(x,y) for x,y in G.edges}
D = nx.Graph()
for e, (i, j) in sorted(owners.items()):
    D.add_edge(i, j, primal=e)

def shortodd(H):
    ans = []
    for r in sorted(H):
        def dfs(p):
            for v in H[p[-1]]:
                if v == r and len(p) >= 3 and len(p) % 2 and p[1] < p[-1]:
                    ans.append(p[:])
                if len(p) < 11 and v > r and v not in p:
                    dfs(p+[v])
        dfs([r])
    return ans

basecycles = shortodd(G)
assert {len(p) for p in basecycles} == {11}
print("base faces in pair-index order:", [canonical(p) for p in faces])
print("base short odd cycles:", len(basecycles))

def cover(pair):
    path = nx.shortest_path(D, *pair)
    neg = {D[x][y]["primal"] for x, y in zip(path, path[1:])}
    H = nx.Graph()
    for (x,y) in owners:
        for s in (0,1):
            H.add_edge(x+n*s, y+n*(s ^ ((x,y) in neg)))
    assert len(H) == 76 and H.number_of_edges() == 88 and nx.is_connected(H)
    # Verify the specified rotation system, not just abstract planarity.
    darts = []
    lens = []
    for p in faces:
        twisted = sum(e in neg for e in boundary(p)) % 2
        for start in range(2-twisted):
            s = start
            lifted = []
            for _ in range(1+twisted):
                for i,x in enumerate(p):
                    y = p[(i+1)%len(p)]
                    lifted.append(x+n*s)
                    s ^= edge(x,y) in neg
            assert s == start and len(lifted) == len(set(lifted))
            darts.extend(zip(lifted,lifted[1:]+lifted[:1]))
            lens.append(len(lifted))
    assert len(set(darts)) == len(darts) == 176
    assert len(H)-H.number_of_edges()+len(lens) == 2
    cyc = shortodd(H)
    assert {len(p) for p in cyc} == {11}
    return H, cyc, neg

def compress(cyc):
    incidence = defaultdict(int)
    for i,p in enumerate(cyc):
        for e in boundary(p):
            incidence[e] |= 1<<i
    classes = defaultdict(list)
    for e,m in incidence.items():
        classes[m].append(e)
    return list(sorted(classes)), classes

def minimal_covers(masks, r):
    # Every inclusion-minimal hitting set chooses at most one edge per class.
    rows = [sum(1<<j for j,m in enumerate(masks) if (m>>i)&1) for i in range(r)]
    def bits(x):
        while x:
            t = x & -x
            yield t
            x ^= t
    def visit(left, available, chosen):
        if not left:
            yield chosen
            return
        cand = min((rows[t.bit_length()-1] & available for t in bits(left)), key=int.bit_count)
        for t in bits(cand):
            available ^= t
            j = t.bit_length()-1
            ch = chosen+(j,)
            # Each selected class must still have a private cycle.
            once = twice = 0
            for z in ch:
                twice |= once & masks[z]
                once |= masks[z]
            if all(masks[z] & ~twice for z in ch):
                yield from visit(left & ~masks[j], available, ch)
    yield from visit((1<<r)-1, (1<<len(masks))-1, ())

summary = Counter()
for pair in combinations(range(len(faces)),2):
    H,cyc,neg = cover(pair)
    masks,classes = compress(cyc)
    hist = Counter()
    compressed = 0
    for ch in minimal_covers(masks,len(cyc)):
        hist[len(ch)] += prod(len(classes[masks[j]]) for j in ch)
        compressed += 1
    key = (len(cyc), len(masks), compressed, tuple(sorted(hist.items())))
    summary[key] += 1
    print("pair",pair,"cycles/classes/minimal class sets/actual sets:",
          len(cyc),len(masks),compressed,sum(hist.values()),flush=True)
print("distinct count profiles:",len(summary))
for (r,c,h,hist),mult in summary.items():
    print(mult,"pairs:",r,c,h,"repair-size histogram",hist)
```
