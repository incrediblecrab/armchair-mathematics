```python
from collections import Counter
from itertools import product

P = set(range(4))
tau = (3, 2, 1, 0)  # (0 3)(1 2)

def deficit(g, c):
    return sum(max(0, min(3, len(nb)) - len({c[w] for w in nb}))
               for nb in g.values())

# Make the collar incidence explicit. Ring j has 2m vertices; the outer
# ring alternates endpoints u_i and inner poles v_i. Each annular cell
# has its two radial sides and either diagonal. Guard every core face.
def collar(m, rings, mask, seam):
    L = 2*m
    def r(j, k):
        return j*L + k % L
    h = rings*L
    c = {}
    faces = []
    for j in range(rings):
        for k in range(L):
            if seam:
                x = 3 if k == 0 else k % 2
                c[r(j,k)] = tau[x] if j % 2 else x
            else:
                c[r(j,k)] = 2*(j % 2) + k % 2
    if not seam:
        c[r(0,0)] = 3
    c[h] = min(P - {c[r(rings-1,k)] for k in range(L)})
    for k in range(L):
        faces.append((r(rings-1,k), r(rings-1,k+1), h))
    for j in range(rings-1):
        for k in range(L):
            a,b,d,e = r(j,k),r(j,k+1),r(j+1,k),r(j+1,k+1)
            if mask >> (j*L+k) & 1:
                faces.extend(((a,b,d), (b,d,e)))
            else:
                faces.extend(((a,b,e), (a,d,e)))

    # At a nonrainbow face no choice of guard color can fix the guard.
    bad = [(f, tuple(c[x] for x in f)) for f in faces
           if len({c[x] for x in f}) != 3]
    if bad:
        return bad, None

    g = {x:set() for x in c}
    def edge(a,b):
        assert a != b
        g[a].add(b)
        g[b].add(a)
    def fresh(color):
        x = len(c)
        c[x] = color
        g[x] = set()
        return x
    for a,b,d in faces:
        edge(a,b); edge(b,d); edge(d,a)
        color, = P - {c[a],c[b],c[d]}
        z = fresh(color)
        for x in (a,b,d):
            edge(z,x)
    for i in range(m):
        u,v,w = r(0,2*i),r(0,2*i+1),r(0,2*i+2)
        word = ((3,2,0) if i == 0 else
                (0,0,2,3) if i == m-1 else (0,2,3,0))
        assert (c[u],c[v],c[w]) == (word[0],1,word[-1])
        path = [u] + [fresh(x) for x in word[1:-1]] + [w]
        t = fresh(1)
        for x,y in zip(path,path[1:]):
            edge(x,y)
        for x in path:
            edge(v,x); edge(t,x)
    return [], deficit(g,c)

print("m rings masks | literal: #nonrainbow guards -> instance count"
      " | max deficit when literal defined | seam max deficit")
for m,rings in ((2,1),(3,1),(2,2),(3,2),(4,2),(2,3),(3,3),(2,4)):
    masks = 1 << (2*m*(rings-1))
    hist = Counter()
    literal_max = seam_max = 0
    for mask in range(masks):
        bad,d = collar(m,rings,mask,False)
        hist[len(bad)] += 1
        if d is not None:
            literal_max = max(literal_max,d)
        bad,d = collar(m,rings,mask,True)
        assert not bad
        seam_max = max(seam_max,d)
    print(m,rings,masks,sorted(hist.items()),literal_max,seam_max)
print("literal failed guard neighborhoods, m=2 rings=2 mask=0:",
      collar(2,2,0,False)[0])

# Parameter-independent seam check: enumerate every ordered ring edge
# that can occur, at either depth parity, and both cell diagonals.
tiles = 0
for x,y in ((3,1),(1,3),(0,1),(1,0)):
    for depth in (0,1):
        a,b = (tau[x],tau[y]) if depth else (x,y)
        d,e = tau[a],tau[b]
        for triangles in (((a,b,d),(b,d,e)), ((a,b,e),(a,d,e))):
            assert all(len(set(f)) == 3 for f in triangles)
            tiles += 1
print("seam ordered edge/depth/diagonal cases certified:", tiles)

# Also test whether the collar extension needs the alternating-ring
# model at all. The core pole p is distinct from both endpoints x,y.
# Use the same color p on the exterior pole. Score both poles and every
# internal path vertex, without help from the core.
for kind in ("short","ordinary"):
    cases = worst = 0
    for p,x,y in product(range(4),repeat=3):
        if p in (x,y) or (kind == "short" and x == y):
            continue
        if x == y:
            a,b = sorted(P-{p,x})
            word = (x,a,b,y)
        else:
            z, = P-{p,x,y}
            word = (x,z,y) if kind == "short" else (x,x,z,y)
        palettes = [set(word),set(word)] + [
            {p,word[i-1],word[i+1]} for i in range(1,len(word)-1)]
        worst = max(worst,sum(max(0,3-len(s)) for s in palettes))
        cases += 1
    print(kind,"admissible pole/endpoint triples, worst deficit:",cases,worst)
```
