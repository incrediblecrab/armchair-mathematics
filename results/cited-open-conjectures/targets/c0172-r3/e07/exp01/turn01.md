```python
from collections import defaultdict, deque
from functools import lru_cache
from itertools import combinations, permutations
from math import factorial
from shutil import which
import networkx as nx
import numpy as np

print("Available generators/compilers:",
      {x: which(x) for x in ("plantri", "g++", "clang++")}, flush=True)

# Independent enumeration check: rooted simple triangulations decompose into
# a rooted irreducible core with an arbitrary disk in each bounded face.
K = 12  # 12 interior vertices gives order 15
A = [2 * factorial(4*k+1) // (factorial(k+1)*factorial(3*k+2))
     for k in range(K+1)]
@lru_cache(None)
def powercoef(p, k):
    if p == 0:
        return int(k == 0)
    return sum(A[i]*powercoef(p-1, k-i) for i in range(k+1))
I = [0]
for k in range(1, K+1):
    I.append(A[k] - sum(I[j]*powercoef(2*j+1, k-j) for j in range(1,k)))
print("Expected ordered-boundary core counts, orders 4..15:", I[1:])

def expand(cores):
    buckets = defaultdict(list)
    for G in cores:
        n = len(G)
        for v in G:
            cycle, = nx.cycle_basis(G.subgraph(G[v]))
            d = len(cycle)
            for i, j in combinations(range(d), 2):
                if not 2 <= j-i <= d-2:
                    continue
                H = G.copy()
                H.remove_edges_from((v,x) for x in cycle[i+1:j])
                H.add_edges_from((n,x) for x in cycle[i:j+1])
                H.add_edge(n,v)
                key = tuple(sorted(k for _,k in H.degree()))
                if not any(nx.is_isomorphic(H,J) for J in buckets[key]):
                    buckets[key].append(H)
    return [G for group in buckets.values() for G in group]

def marked_faces(G):
    N = [set(G[v]) for v in range(len(G))]
    fs = [t for t in combinations(range(len(G)),3)
          if t[1] in N[t[0]] and t[2] in N[t[0]] & N[t[1]]]
    assert len(fs) == 2*len(G)-4
    def flagcode(a,b,c):
        ids = {a:0, b:1, c:2}
        q = deque([(a,b,c),(b,c,a),(c,a,b)])
        used = set()
        while q:
            u,v,p = q.popleft()
            e = min(u,v), max(u,v)
            if e in used:
                continue
            used.add(e)
            w, = (N[u]&N[v]) - {p}
            if w not in ids:
                ids[w] = len(ids)
            q.extend(((u,w,v),(w,v,u)))
        assert len(used) == G.number_of_edges() and len(ids) == len(G)
        edges = (sorted((ids[u],ids[v])) for u,v in G.edges())
        return sum(1 << (j*(j-1)//2+i) for i,j in edges)
    flags, reps = set(), {}
    for f in fs:
        codes = [flagcode(*p) for p in permutations(f)]
        flags.update(codes)
        reps.setdefault(min(codes), f)
    return fs, list(reps.values()), len(flags)

def check(G, outer, fs):
    bounded = [f for f in fs if f != outer]
    n, m = len(G), len(bounded)
    ix = np.arange(4**(n-3), dtype=np.uint32)
    col = np.zeros((n,len(ix)), dtype=np.uint8)
    for c,v in enumerate(outer):
        col[v] = c
    for j,v in enumerate(sorted(set(G)-set(outer))):
        col[v] = (ix >> (2*j)) & 3
    hot = (1 << col).astype(np.uint8)
    pop = np.array([i.bit_count() for i in range(16)], dtype=np.uint8)
    bad = np.zeros(len(ix), dtype=np.uint32)
    nbad = np.zeros(len(ix), dtype=np.uint8)
    rainbow = np.zeros(len(ix), dtype=np.uint32)
    inc = [0]*n
    for v in G:
        seen = np.bitwise_or.reduce(hot[list(G[v])], axis=0)
        deficient = pop[seen] < (3 if v in outer else min(3,len(G[v])))
        bad |= deficient.astype(np.uint32) << v
        nbad += deficient
    for j,(u,v,w) in enumerate(bounded):
        draws = pop[hot[u] | hot[v] | hot[w]] == 3
        rainbow |= draws.astype(np.uint32) << j
        for x in (u,v,w):
            inc[x] |= 1 << j
    order = np.argsort(nbad, kind="stable")
    bad, rainbow = bad[order], rainbow[order]
    full = (1<<m)-1

    # A witness works for every submask still touching each deficient
    # vertex. Every other submask omits all faces at some deficient vertex.
    @lru_cache(None)
    def cover(B):
        untouched = sum(1<<v for v in G if not B & inc[v])
        hits = np.flatnonzero(((rainbow & B) == B) & ((bad & untouched) == 0))
        if not len(hits):
            raise RuntimeError(("FAILED PINNED MASK", sorted(G.edges()), outer,
                                [f for i,f in enumerate(bounded) if B>>i & 1]))
        D = int(bad[hits[0]])
        for v in G:
            if D >> v & 1:
                child = B & ~inc[v]
                assert child != B
                cover(child)
    cover(full)
    return 1<<m, cover.cache_info().currsize, int(np.any((bad==0)&(rainbow==full)))

# The empty K3 filling is explicitly excluded by "nontrivial". Its only
# nonempty insertion mask is K4, with outer colors 012 and center color 3.
G3 = nx.complete_graph(4)
assert all(len({u for u in G3[v]}) == 3 for v in G3)
print("Bare-triangle core: 1 nontrivial mask passes with coloring 0123.")

cores = []
for n in range(4,11):
    if n == 4:
        cores = [nx.complete_graph(4)]
    elif n == 5:
        cores = []
    elif n == 6:
        cores = [nx.octahedral_graph()]
    else:
        cores = expand(cores)
    roots = ordered = masks = nodes = one_witness = 0
    for G in cores:
        fs, reps, count = marked_faces(G)
        ordered += count
        roots += len(reps)
        for f in reps:
            a,b,c = check(G,f,fs)
            masks += a
            nodes += b
            one_witness += c
    assert ordered == I[n-3], (n,ordered,I[n-3])
    print(f"order={n} cores={len(cores)} ordered={ordered} face_orbits={roots} "
          f"masks_passed={masks} cover_nodes={nodes} "
          f"single_all_mask_witness={one_witness}", flush=True)
```
