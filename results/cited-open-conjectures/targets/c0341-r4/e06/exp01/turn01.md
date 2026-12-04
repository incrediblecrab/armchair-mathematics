```python
from collections import Counter, deque
from itertools import combinations
import networkx as nx
import numpy as np

def control():
    G = nx.cycle_graph(4)
    for s in (0, 1):
        u, v, w, a, b, c = range(len(G), len(G) + 6)
        G.add_nodes_from((u, v, w, a, b, c))
        x, y = s, (s + 2) % 4
        G.add_edges_from(((y,u),(y,v),(u,a),(v,a),(w,b),(w,c),(a,b),(a,c)))
        for i, j, length in ((u,v,11),(b,c,11),(x,w,7)):
            nx.add_path(G, [i, *range(len(G), len(G) + length - 1), j])
    return G

def faces(G):
    planar, emb = nx.check_planarity(G)
    assert planar
    seen, ans = set(), []
    for u in emb:
        for v in emb[u]:
            if (u,v) not in seen:
                f = tuple(emb.traverse_face(u,v,seen))
                ans.append(min(p[i:] + p[:i] for p in (f,f[::-1]) for i in range(len(f))))
    return sorted(ans)

def odd_girth(G):
    best = float("inf")
    for s in G:
        dist, q = {(s,0): 0}, deque([(s,0)])
        while q:
            u, p = q.popleft()
            d = dist[u,p] + 1
            if d >= best:
                continue
            for v in G[u]:
                z = (v,1-p)
                if z not in dist:
                    dist[z] = d
                    if z == (s,1):
                        best = d
                    else:
                        q.append(z)
    return best

M = np.array([m for m in range(8192) if not m & ((m << 1) | (m >> 12))], dtype=np.int32)
pc = np.array([i.bit_count() for i in range(8192)], dtype=np.int16)
sizes = pc[M]
idx = np.full(8192, -1, dtype=np.int32)
idx[M] = np.arange(len(M))
assert len(M) == 521

# Exact max-sum elimination, one integer column for each pinned rim mask.
# The result includes the selected rim vertices.
def profile(G, face=(), masks=(0,)):
    masks = np.asarray(masks)
    pos = {u:i for i,u in enumerate(face)}
    penalty = len(G) + 1
    factors = []
    for u in G:
        z = np.array([[0],[1]], dtype=np.int32)
        if u in pos:
            wrong = np.arange(2)[:,None] != ((masks >> pos[u]) & 1)
            z = z - penalty * wrong
        factors.append(((u,), z))
    edge = np.array([[0,0],[0,-penalty]], dtype=np.int32)[:,:,None]
    for u,v in G.edges:
        factors.append((tuple(sorted((u,v))), edge))
    adj = {u:set(G[u]) for u in G}
    while adj:
        u = min(adj, key=lambda x:(len(adj[x]),x))
        nbs = adj.pop(u)
        for v in nbs:
            adj[v].remove(u)
            adj[v].update(nbs - {v})
        use = [(s,z) for s,z in factors if u in s]
        factors = [(s,z) for s,z in factors if u not in s]
        scope = sorted(set().union(*(s for s,z in use)))
        total = sum(z.reshape(tuple(2 if v in s else 1 for v in scope) + (-1,))
                    for s,z in use)
        factors.append((tuple(v for v in scope if v != u), total.max(axis=scope.index(u))))
    return sum(z for s,z in factors)

H = control()
F = faces(H)
print("control (n,m,odd girth), face lengths:", (len(H),H.number_of_edges(),odd_girth(H)),
      dict(Counter(map(len,F))), flush=True)
assert len(H) == 68 and H.number_of_edges() == 78 and all(len(f) == 13 for f in F)
P = [profile(H,f,M) for f in F]

perms = {}
for d in (1,-1):
    for r in range(13):
        m2 = sum(((M >> ((r+d*j)%13)) & 1) << j for j in range(13))
        perms[d,r] = idx[m2]
        assert min(perms[d,r]) >= 0
hist, chosen = Counter(), None
for i,p in enumerate(P):
    for j,q in enumerate(P):
        for (d,r), perm in perms.items():
            val = int((p + q[perm] - sizes).max())
            hist[val] += 1
            if val == 56 and chosen is None:
                chosen = i,j,d,r
print("gluing alpha histogram:", sorted(hist.items()), "chosen (i,j,d,r):", chosen, flush=True)
assert chosen is not None
i,j,d,r = chosen
rename = {F[j][h]:F[i][(r+d*h)%13] for h in range(13)}
rename.update({u:68+h for h,u in enumerate(sorted(set(H)-set(F[j])))})
D = nx.compose(H,nx.relabel_nodes(H,rename))
DF = faces(D)
print("glued rims:", F[i], F[j])
print("double (n,m,odd girth,alpha), face lengths:",
      (len(D),D.number_of_edges(),odd_girth(D),int(profile(D)[0])),dict(Counter(map(len,DF))),flush=True)
assert len(D) == 123 and all(len(f) == len(set(f)) == 13 for f in DF)

# Each placement records cyclic anchors and the arm length at each anchor.
placements = []
tabs = []
for a,b,c in combinations(range(13),3):
    arms = (c-b,13-c+a,b-a)
    if sum(L%2 for L in arms) != 1:
        continue
    anchors = (a,b,c)
    table = np.full(len(M), -100, dtype=np.int16)
    for hub in (0,1):
        val = np.full(len(M), hub, dtype=np.int16)
        legal = np.ones(len(M),dtype=bool)
        for u,L in zip(anchors,arms):
            pin = (M >> u) & 1
            if L == 1 and hub:
                legal &= pin == 0
            val += ((L-pin-hub)//2).astype(np.int16)
        table[legal] = np.maximum(table[legal],val[legal])
    placements.append((anchors,arms))
    tabs.append(table)
tabs = np.stack(tabs)
DP = [profile(D,f,M) for f in DF]
one = Counter(int(v) for p in DP for v in (tabs+p).max(axis=1))
print("one-tripod placements, distinct interior tables, exact double alpha histogram:",
      len(tabs), len({z.tobytes() for z in tabs}), sorted(one.items()), flush=True)

# Check whether arbitrary nesting can instead be excluded by coloring extension.
# In an (11:5)-colored C13, ten colors occur six times and one occurs five
# times. A six-set is forced by its unique edge with both endpoints vacant.
def holes(m):
    return [h for h in range(13) if not ((m>>h | m>>((h+1)%13)) & 1)]
six = {holes(int(m))[0]:int(m) for m in M[sizes==6]}
palette = np.array([m for m in range(2048) if m.bit_count()==5])
hubhist, failures = Counter(), []
for weak in map(int,M[sizes==5]):
    classes = [weak]+[six[h] for h in range(13) if h not in holes(weak)]
    S = [sum(((m>>v)&1)<<col for col,m in enumerate(classes)) for v in range(13)]
    assert len(classes)==11 and all(s.bit_count()==5 for s in S)
    assert not any(S[h]&S[(h+1)%13] for h in range(13))
    overlap = pc[np.bitwise_and(palette[:,None],np.array(S))]
    can = {(v,L): (overlap[:,v] <= L//2 if L%2 else 5-overlap[:,v] <= L//2)
           for v in range(13) for L in range(1,12)}
    for anchors,arms in placements:
        keys = list(zip(anchors,arms))
        n = int(np.count_nonzero(can[keys[0]] & can[keys[1]] & can[keys[2]]))
        hubhist[n] += 1
        if not n and len(failures)<5:
            failures.append((weak,anchors,arms))
print("all boundary color orbits x tripod placements: feasible hub-count histogram:",
      sorted(hubhist.items()))
print("first nonextending (weak mask,anchors,arms):",failures)
```
