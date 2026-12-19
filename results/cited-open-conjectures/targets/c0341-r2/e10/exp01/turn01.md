```python
import itertools as it
import tempfile
from pathlib import Path
from functools import lru_cache
from collections import Counter
import networkx as nx
import numpy as np

out = Path(tempfile.mkdtemp(prefix="three_block_repair_"))
print("artifact directory:", out, flush=True)

def block(k, t):
    q = 2*k + 1
    n = q*(t+1) + 2
    g = nx.cycle_graph(n)
    for i in range(1, t+1):
        for x in (-i, 1-i):
            g.add_edge(x % n, (x + q*i + 1) % n)
    return g

def maximum_sets(g):
    nb = [sum(1 << u for u in g[v]) for v in range(len(g))]
    full = (1 << len(g)) - 1
    @lru_cache(None)
    def alpha(s):
        if not s:
            return 0
        b = s & -s
        return max(alpha(s ^ b), 1 + alpha(s & ~b & ~nb[b.bit_length()-1]))
    def gen(s, chosen):
        if not s:
            yield chosen
            return
        b = s & -s
        rest = s ^ b
        if alpha(rest) == alpha(s):
            yield from gen(rest, chosen)
        rest &= ~nb[b.bit_length()-1]
        if 1 + alpha(rest) == alpha(s):
            yield from gen(rest, chosen | b)
    return alpha(full), list(gen(full, 0))

def possible_face_sets(g):
    # Every facial boundary is a simple cycle since the block is 2-connected.
    # A planar hub augmentation certifies cofaciality of all its neighbors.
    found = set()
    for a in g:
        def dfs(v, path, seen):
            for u in g[v]:
                if u == a and len(path) >= 3 and path[1] < v:
                    found.add(tuple(sorted(path)))
                elif u > a and u not in seen:
                    dfs(u, path + [u], seen | {u})
        dfs(a, [a], {a})
    maximal = []
    for c in sorted(found, key=len, reverse=True):
        s = frozenset(c)
        if any(s <= f for f in maximal):
            continue
        h = g.copy()
        h.add_edges_from((len(g), v) for v in c)
        if nx.check_planarity(h)[0]:
            maximal.append(s)
    return maximal

perms = list(it.permutations(range(4)))
@lru_cache(None)
def reorders(mask):
    ans = []
    for p in perms:
        m = 0
        for s in range(16):
            if mask >> s & 1:
                z = sum(((s >> v) & 1) << j for j,v in enumerate(p))
                m |= 1 << z
        ans.append(m)
    return ans

for k in (2, 3):
    allcounts = Counter()
    for t in range(1, 5):
        g = block(k,t)
        alpha, mis = maximum_sets(g)
        assert alpha == k*(t+1)+1
        faces = possible_face_sets(g)
        fours = sorted({c for f in faces for c in it.combinations(sorted(f),4)})
        bits = [sum(1 << i for i,s in enumerate(mis) if s >> v & 1) for v in g]
        univ = (1 << len(mis))-1
        pair = {(a,b): (univ & ~(bits[a]|bits[b]), bits[a] & ~bits[b],
                        bits[b] & ~bits[a], bits[a] & bits[b])
                for a,b in it.combinations(g,2)}
        V = np.array(fours, dtype=np.uint8)
        signatures = []
        for a,b,c,d in fours:
            x,y = pair[a,b], pair[c,d]
            m = sum(1 << (i+4*j) for j in range(4) for i in range(4) if x[i]&y[j])
            signatures.append(reorders(m))
        masks = np.array(signatures, dtype=np.uint16).ravel()
        terms = V[:, np.array(perms)].reshape(-1,4)
        counts = Counter(dict(zip(*[z.tolist() for z in np.unique(masks, return_counts=True)])))
        allcounts.update(counts)
        np.savez_compressed(out/f"k{k}t{t}.npz", terms=terms, masks=masks,
                            mis=np.array(mis,dtype=np.uint64))
        print("k,t,n,alpha,#maxima,#cofacial ordered tuples,#profiles:",
              k,t,len(g),alpha,len(mis),len(terms),len(counts), flush=True)

    P = np.array(sorted(allcounts), dtype=np.uint16)
    nP = len(P)
    transpose = np.array([sum(((m >> (i+4*j))&1) << (j+4*i)
                              for i in range(4) for j in range(4))
                          for m in range(65536)], dtype=np.uint16)
    # sub[m] counts available third profiles contained in m.
    sub = np.zeros(65536,dtype=np.int32)
    sub[P] = 1
    for bit in range(16):
        z = sub.reshape(-1,2,1 << bit)
        z[:,1] += z[:,0]
    cols = [(P >> (4*j)) & 15 for j in range(4)]
    empty_triples = 0
    active = set()
    examples = []
    pair_rows = []
    for ii,pa in enumerate(P.tolist()):
        ac = [(pa >> (4*j)) & 15 for j in range(4)]
        lut = np.array([((ac[0] if s&1 else 0) | (ac[1] if s&2 else 0) |
                         (ac[2] if s&4 else 0) | (ac[3] if s&8 else 0))
                        for s in range(16)],dtype=np.uint16)
        ab = lut[cols[0]] | (lut[cols[1]] << 4) | (lut[cols[2]] << 8) | (lut[cols[3]] << 12)
        forbidden = transpose[ab]
        nums = sub[65535 ^ forbidden]
        empty_triples += int(nums.sum())
        js = np.flatnonzero(nums)
        if len(js):
            active.add(pa)
            pair_rows.extend((pa,int(P[j]),int(forbidden[j])) for j in js)
            if len(examples) < 3:
                j = js[0]
                pc = int(P[np.flatnonzero((P & forbidden[j]) == 0)[0]])
                examples.append((pa,int(P[j]),pc))
    np.save(out/f"pairs{k}.npy", np.array(pair_rows,dtype=np.uint16).reshape(-1,3))
    print("k,#pooled profiles,#active profiles,#active ordered profile pairs,"
          "#ordered empty profile triples:", k,nP,len(active),len(pair_rows),empty_triples)
    print("example empty profile triples (decimal 16-bit masks):",examples,flush=True)
```

