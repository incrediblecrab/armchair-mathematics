```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import permutations
from shutil import which
import networkx as nx

# The log's explicitly encoded parent with vertex 4 deleted.
g6 = b"QhfBKWFAWD`B?bA@b?GCFK_Nw??"
G = nx.from_graph6_bytes(g6)
ok, emb = nx.check_planarity(G)
assert ok
rim = list(emb.neighbors_cw_order(4))
j = rim.index(min(rim))
rim = rim[j:] + rim[:j]
rim = min(rim, rim[:1] + rim[:0:-1])
r = len(rim)
seen = set()
faces = []
for u in G:
    for v in G[u]:
        if (u,v) not in seen:
            f = emb.traverse_face(u,v,seen)
            assert len(f) == 3
            if 4 not in f:
                faces.append(tuple(sorted(f)))
H = G.copy()
H.remove_node(4)
edges = lambda g: {tuple(sorted(e)) for e in g.edges()}
cycle = {tuple(sorted((rim[i-1],rim[i]))) for i in range(r)}
assert edges(H.subgraph(rim)) == cycle
print("parent", g6.decode(), "rim", rim, "bounded faces", sorted(faces))
print("disk degrees", sorted(H.degree()), "compiler", which("c++"), flush=True)

# Check the log's independent binary fingerprint before using this parent.
V = sorted(H)
ix = {v:i for i,v in enumerate(x for x in V if x != 17)}
neigh = [(sum(1 << ix[w] for w in H[v] if w != 17), 17 in H[v]) for v in V]
B = [a for a in range(1 << len(ix)) if all((a&m) and (pin or (a&m)!=m)
                                              for m,pin in neigh)]
print("binary fingerprint pinned at 17:", len(B), flush=True)
assert len(B)==15994

# First exact screen: proper core colorings satisfying every neighborhood
# are simultaneous certificates for EVERY bounded-face marking. Do not
# require a seam neighborhood to pass on either individual half.
perms = list(permutations(range(4)))
@lru_cache(None)
def table(seam, cut):
    h = H.copy()
    if cut:
        h.remove_edge(*cut)
    private = set(h)-set(seam)
    start = next(f for f in faces if not cut or not set(cut)<=set(f))
    c = dict(zip(start,(0,1,2)))
    out = defaultdict(Counter)
    adj = {v:tuple(h[v]) for v in h}
    def visit():
        if len(c) < len(h):
            v = max((v for v in h if v not in c),
                    key=lambda v:(len({c[w] for w in adj[v] if w in c}),len(adj[v])))
            avail = set(range(4)) - {c[w] for w in adj[v] if w in c}
            for k in avail:
                c[v] = k
                visit()
                del c[v]
            return
        masks = {v:sum(1<<k for k in {c[w] for w in adj[v]}) for v in h}
        if any(masks[v].bit_count()<min(3,len(adj[v])) for v in private):
            return
        for p in perms:
            if p[c[seam[0]]] != 0:
                continue
            colors = tuple(p[c[v]] for v in seam)
            sets = tuple(sum(1<<p[k] for k in range(4) if masks[v]>>k&1)
                         for v in seam)
            out[colors][sets] += 1
    visit()
    return out

def count(a,b,ca,cb):
    A,B = table(a,ca),table(b,cb)
    total = 0
    for s in A.keys() & B.keys():
        for x,m in A[s].items():
            for y,n in B[s].items():
                if all((i|j).bit_count()>=3 for i,j in zip(x,y)):
                    total += m*n
    return total

def path(i,d,k):
    return tuple(rim[(i+d*t)%r] for t in range(k))

for mode in ("path","cut"):
    ans = []
    for i in range(r):
        for j in range(r):
            for d in (-1,1):
                if mode=="path":
                    a,b = path(i,1,4),path(j,d,4)
                    ca=cb=()
                else:
                    # i is the left start of the deleted edge, j its right
                    # image. Rotating this tuple enumerates all alignments.
                    a,b = path(i,1,r),path(j,d,r)
                    ca,cb = tuple(sorted(a[:2])),tuple(sorted(b[:2]))
                ans.append((count(a,b,ca,cb),i,j,d))
    print(mode, "identifications",len(ans),"zero proper universal",sum(x[0]==0 for x in ans),
          "pinned proper universal range",min(ans),max(ans),
          "zero IDs", [x[1:] for x in ans if not x[0]],flush=True)
```
