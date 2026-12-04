```python
from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter
import numpy as np

# Fix just A at size five. Vertices of B,C,D have one of 16 possible
# neighborhood masks in A; no bound on multiplicities or on B,C,D.
m = np.array([s for s in range(32) if s.bit_count() <= 2])
K = len(m)
E4 = list(combinations(range(4),2))
def edgecode(edges):
    es = {tuple(sorted(e)) for e in edges}
    return sum(1<<i for i,e in enumerate(E4) if e in es)

# Two adjacent A vertices and four specified outside vertices. Enumerate
# every ordered induced path, tabulated by the graph and the two rows.
bad = np.zeros((64,16,16),bool)
for p in permutations(range(6)):
    es = {tuple(sorted(e)) for e in zip(p,p[1:])}
    if (4,5) not in es:
        continue
    h = edgecode(es)
    i,j = (sum(1<<k for k in range(4) if (k,v) in es) for v in (4,5))
    bad[h,i,j] = True
grid = np.ogrid[tuple(slice(0,K) for _ in range(4))]
rows = [sum(((m[g]>>i)&1)<<v for v,g in enumerate(grid)) for i in range(5)]
@lru_cache(None)
def good(h):
    ok = np.ones((K,)*4,bool)
    for i,j in combinations(range(5),2):
        ok &= ~bad[h,rows[i],rows[j]]
    return ok

# A triple has one vertex per outside clique. Flag bits are BC,BD,CD.
# With B,C fixed as guards and an arbitrary already-present D vertex,
# demand a witness using A and D. The two D witnesses may be true-twin
# copies of existing vertices, so forcing fresh indices loses no models.
triedges = list(combinations(range(3),2))
def permflag(f,p):
    return sum(((f >> triedges.index(tuple(sorted((p[i],p[j])))))&1)<<k
               for k,(i,j) in enumerate(triedges))
def symclose(live):
    old = live.copy()
    for p in permutations(range(3)):
        for f in range(8):
            live[:,:,:,f] &= old[:,:,:,permflag(f,p)].transpose(tuple(np.argsort(p)))

def hpair(e,r):
    return edgecode([(2,3)] + ([(0,1)] if e else []) +
                    ([(0,2)] if r&1 else []) + ([(1,2)] if r&2 else []))

def extend_pair(live):
    out = live.copy()
    for x in range(K):
        for y in range(K):
            avail = 31 ^ (m[x] | m[y])
            diff = (m[:,None] & ~m[None,:] & avail) != 0
            inc = diff & diff.T
            for e in range(2):
                at = live[x,y,:,e]
                # Possible witness mask pairs in D. Each misses both
                # guards, and the two orientations into A must exist.
                W = inc & good(hpair(e,0))[x,y] & at[:,None] & at[None,:]
                for r in range(4):
                    # R[z,i]: existing D vertex z and witness i may
                    # coexist without an induced path through two of A.
                    R = good(hpair(e,r))[x,y]
                    out[x,y,:,e+2*r] &= ((R @ W) & R).any(axis=1)
    symclose(out)
    return out

# A second obligation: guards a in A and x in B need a C4 c0,c1,d0,d1.
# Precompute all compatible 4-tuples of masks for this C4, keeping all
# existing triple constraints. Also project the resulting witnesses onto
# a preexisting vertex z of C: z may see d0,d1 in any of four ways.
# For exact P6 checks on these six outside vertices, triples in C cannot
# occur in a path; enumerate the relevant <=2-A projections explicitly.
C4edges = {(0,1),(2,3),(0,2),(1,3)}
Cg = np.indices((K,)*4,dtype=np.int8).reshape(4,-1)
def induced_code(edges,order):
    return edgecode([(i,j) for i,j in E4 if tuple(sorted((order[i],order[j]))) in edges])
def root_seeds(x):
    G = C4edges
    ok = np.ones(Cg.shape[1],bool)
    # x is vertex 4, isolated from the C4
    for inds in combinations(range(5),4):
        h = induced_code(G,inds)
        idx = tuple(x if i==4 else Cg[i] for i in inds)
        ok &= good(h)[idx]
    return Cg[:,ok]

seed = [root_seeds(x) for x in range(K)]
print("anchor masks / (x, ordered C4 mask tuples) before obligations:",
      K,sum(s.shape[1] for s in seed),flush=True)

# For fixed x,z and edge xz, impose the a,x obligation while retaining
# z. Its four witness vertices must all avoid a. For each surviving seed,
# try each of the four possible patterns of z's edges to d0,d1.
# The resulting local graph has 6 outside vertices; use a table for P6
# involving zero or one A vertex, in addition to the cached two-A test.
def pathgraph(E,n):
    if len(E)!=n-1:
        return False
    adj = [set() for _ in range(n)]
    for i,j in E:
        adj[i].add(j); adj[j].add(i)
    if sorted(map(len,adj)) != [1,1]+[2]*(n-2):
        return False
    q = [0]; seen = {0}
    for v in q:
        for u in adj[v]-seen:
            seen.add(u); q.append(u)
    return len(q)==n

@lru_cache(None)
def extra_tests(e,r):
    # 0,1 in C; 2,3 in D; 4=x in B; 5=z in C.
    G = C4edges | {(0,5),(1,5)}
    if e: G = G | {(4,5)}
    if r&1: G = G | {(2,5)}
    if r&2: G = G | {(3,5)}
    checks = [(I,induced_code(G,I)) for I in combinations(range(6),4) if 5 in I]
    checks = [(I,h) for I,h in checks if bad[h].any()]
    singles = []
    for I in combinations(range(6),5):
        if 5 not in I:
            continue
        H = {(i,j) for i,j in combinations(range(5),2) if (I[i],I[j]) in G}
        forbidden = [s for s in range(32) if
                     pathgraph(H | {(i,5) for i in range(5) if s>>i&1},6)]
        if forbidden:
            singles.append((I,np.isin(np.arange(32),forbidden)))
    return pathgraph(G,6),checks,singles

def pair_projection(live):
    pairs = np.zeros((K,K,2),bool)
    for x in range(K):
        S = seed[x]
        ok = np.ones(S.shape[1],bool)
        for i,j in ((0,2),(0,3),(1,2),(1,3)):
            ok &= live[x,S[i],S[j],4*int((i,j) in C4edges)]
        S = S[:,ok]
        used = np.bitwise_or.reduce(m[S],axis=0)
        for z in range(K):
            for e in (0,1):
                if not live[x,z,:,e::2].any():
                    continue
                need = 31
                for r in range(4):
                    if not need or not len(used):
                        break
                    illegal,checks,singles = extra_tests(e,r)
                    if illegal:
                        continue
                    idx = (*S,x,z)
                    ok = (used & need) != need
                    for j in (2,3):
                        ok &= live[x,z,S[j],e + 4*((r>>(j-2))&1)]
                    for I,h in checks:
                        ok &= good(h)[tuple(idx[i] for i in I)]
                    for I,tab in singles:
                        for a in range(5):
                            sig = sum(((m[idx[t]]>>a)&1)<<k for k,t in enumerate(I))
                            ok &= ~tab[sig]
                    if ok.any():
                        need &= int(np.bitwise_and.reduce(used[ok]))
                pairs[x,z,e] = not need
    return pairs & pairs.transpose(1,0,2)

live = np.ones((K,K,K,8),bool)
for step in range(1,31):
    old = live.copy()
    live = extend_pair(live)
    before = int(live.sum())
    pr = pair_projection(live)
    for f in range(8):
        live[:,:,:,f] &= pr[:,:,f&1][:,:,None]
    symclose(live)
    print("round",step,"triples after (B,C) obligations",before,
          "supported (B,C) types by adjacency",pr.sum(axis=(0,1)).tolist(),
          "triples after (a,B) obligations",int(live.sum()),flush=True)
    if not live.any() or np.array_equal(old,live):
        break
print("surviving B masks:",m[live.any(axis=(1,2,3))].tolist())
```
