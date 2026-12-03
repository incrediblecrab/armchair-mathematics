```python
from itertools import permutations, product, combinations
from collections import Counter, defaultdict
import networkx as nx
import numpy as np

# Bits 0:5, 5:10, 10:15 are D01,D02,D12 (target minus source).
# Bits 15:17, 17:19, 19:21 select +/-1 and +/-2 in each layer.
F = (1 << 15) - 1
pairs = [(0,1), (0,2), (1,2)]
def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b
def rot(s,t):
    t %= 5
    return ((s << t) | (s >> (5-t))) & 31
def scale(s,a):
    return sum(1 << (a*j % 5) for j in bits(s))
def pack(x,y,z):
    return x | (y << 5) | (z << 10)
def unpack(q):
    return q & 31, (q >> 5) & 31, (q >> 10) & 31

# Quotient first by independent choices of layer origins.
canon = [-1]*32768
weight = {}
for q in range(32768):
    if canon[q] >= 0:
        continue
    x,y,z = unpack(q)
    orb = {pack(rot(x,u),rot(y,v),rot(z,v-u)) for u,v in product(range(5),repeat=2)}
    assert min(orb) == q
    for w in orb:
        canon[w] = q
    weight[q] = len(orb)

acts = list(product(permutations(range(3)), range(1,5)))
ins = []
for p,a in acts:
    def transform(i):
        xs = [(i >> (2*h)) & 3 for h in p]
        if a in (2,3):
            xs = [((s & 1)<<1) | (s>>1) for s in xs]
        return sum(s << (2*h) for h,s in enumerate(xs))
    ins.append([transform(i) for i in range(64)])

outer = {}
for q in weight:
    ds = dict(zip(pairs,unpack(q)))
    ds.update({(j,i):scale(s,-1) for (i,j),s in list(ds.items())})
    outer[q] = [canon[pack(*(scale(ds[p[i],p[j]],a) for i,j in pairs))]
                for p,a in acts]

def graph(m):
    q = m & F
    inside = m >> 15
    A = [0]*15
    for i in range(3):
        s = (0,18,12,30)[(inside >> (2*i)) & 3]
        for j in range(5):
            A[5*i+j] = rot(s,j) << (5*i)
    for (i,k),s in zip(pairs,unpack(q)):
        for j in range(5):
            A[5*i+j] |= rot(s,j) << (5*k)
            A[5*k+j] |= rot(scale(s,-1),j) << (5*i)
    return A

def connected(A):
    seen = 1
    frontier = 1
    while frontier:
        nb = 0
        for u in bits(frontier):
            nb |= A[u]
        frontier = nb & ~seen
        seen |= frontier
    return seen == F

def has_p6(A):
    def extend(v,available,n):
        cand = A[v] & available
        if n == 5:
            return bool(cand)
        left = available & ~(A[v] | (1 << v))
        return any(extend(w,left,n+1) for w in bits(cand))
    # Every first vertex translates to the origin of its own layer.
    return any(extend(v,F ^ (1<<v),1) for v in (0,5,10))

def resistant(A, nr=15):
    # Ordered cop placements, robber restricted to the first nr vertices.
    n = len(A)
    full = (1<<nr)-1
    closed = np.array([s | (1<<u) for u,s in enumerate(A)],dtype=np.int32)
    nb = [list(bits(int(s))) for s in closed]
    d = max(map(len,nb))
    ix = np.array([xs + [xs[0]]*(d-len(xs)) for xs in nb])
    W = full & ~(closed[:,None] | closed[None,:])
    # Tables for union of the robber's closed neighborhoods.
    def table(start,sz):
        t = [0]*(1<<sz)
        for k in range(1,len(t)):
            b = k & -k
            t[k] = t[k^b] | (int(closed[start+b.bit_length()-1]) & full)
        return np.array(t,dtype=np.int32)
    lo,hi = table(0,8),table(8,nr-8)
    while W.min() != 0:
        reply = lo[W & 255] | hi[W >> 8]
        first = np.bitwise_and.reduce(reply[ix,:],axis=1)
        both = np.bitwise_and.reduce(first.T[ix,:],axis=1).T
        new = W & both
        if np.array_equal(new,W):
            return True
        W = new
    return False

def nxgraph(A):
    G = nx.Graph()
    G.add_nodes_from(range(len(A)))
    G.add_edges_from((u,v) for u,s in enumerate(A) for v in bits(s) if u<v)
    return G

seen = bytearray(1<<21)
stages = defaultdict(lambda:[0,0])
buckets = defaultdict(list)
def tally(k,w):
    stages[k][0] += 1
    stages[k][1] += w
for q,images in outer.items():
    for i in range(64):
        m = q | (i<<15)
        if seen[m]:
            continue
        orb = {r | (ins[a][i]<<15) for a,r in enumerate(images)}
        w = sum(weight[k & F] for k in orb)
        for k in orb:
            seen[k] = 1
        tally("all",w)
        A = graph(m)
        if max(map(int.bit_count,A)) > 7:
            continue
        tally("degree",w)
        if not connected(A):
            continue
        tally("connected",w)
        if has_p6(A):
            continue
        tally("P6-free",w)
        if not resistant(A):
            continue
        tally("resistant",w)
        G = nxgraph(A)
        key = (tuple(sorted(map(int.bit_count,A))),tuple(sorted(nx.triangles(G).values())))
        for c in buckets[key]:
            if nx.is_isomorphic(c[0],G):
                c[2] += 1
                c[3] += w
                break
        else:
            buckets[key].append([G,m,1,w])
assert stages["all"][1] == 1<<21
print("stage: [normalizer orbits, original masks]",dict(stages))
classes = sorted((m,o,w) for cs in buckets.values() for _,m,o,w in cs)
print("resistant isomorphism classes:",len(classes))
print("(representative mask, normalizer orbits, original masks):",classes)
K = nx.Graph()
P = list(combinations(range(6),2))
K.add_nodes_from(range(15))
K.add_edges_from((i,j) for i,j in combinations(range(15),2) if set(P[i]).isdisjoint(P[j]))
print("KG(6,2) representative:",[m for m,_,_ in classes if nx.is_isomorphic(nxgraph(graph(m)),K)])
```
