```python
import time
from collections import Counter, defaultdict
from functools import lru_cache

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

start = time.monotonic()
M, U = 31, 1023
X = np.arange(1024, dtype=np.int16)
ranks = np.array([x.bit_count() for x in range(1024)], dtype=np.int8)
P = X[ranks == 5]
T = np.array([[t for t in range(1024) if (t & int(s)) == t] for s in P],
             dtype=np.int16)
C = np.array([np.searchsorted(ts, X & s) for s, ts in zip(P, T)], dtype=np.int32)
C += 32 * np.arange(252, dtype=np.int32)[:, None]
G = csr_matrix(((X[:,None] & X) == X[:,None]) & (X[:,None] != X))
root = X[(((X & M) != X) & ((X & M) != M)) | (X == M)]

@lru_cache(maxsize=2048)
def reps(cells):
    ok = T != (P[:,None] & M)
    for b in cells:
        unused = (P[:,None] ^ T) & b
        ok &= (unused == 0) | ((T & b) < (unused & -unused))
    return ok

def split(cells, s, t):
    return tuple(sorted(x for b in cells for p in (U ^ s, s ^ t, t) if (x := b & p)))

def match(a):
    g = G[a][:,a]
    p = maximum_bipartite_matching(g, perm_type="column")
    return int(np.count_nonzero(p < 0)), g, p

def extract(a, gt, p):
    free = p < 0
    left = free.copy()
    while True:
        right = gt @ left
        nxt = free | right[p]
        if np.array_equal(nxt, left):
            A = a[left & ~right]
            assert len(A) == int(free.sum()) and M in A
            return A
        left = nxt

def trace_counts(A):
    return np.bincount(C[:,A].ravel(), minlength=8064).reshape(252,32)

def check(A):
    counts = trace_counts(A)
    sh = counts.all(axis=1)
    if not sh.any():
        f = [M] + [int(x) for x in A if x != M][:210]
        assert len(set(f)) == 211
        assert all(x == y or (x & y) != x for x in f for y in f)
        missing = []
        for s,ts in zip(P.tolist(), T.tolist()):
            realized = {s & x for x in f}
            missing.append((s,next(t for t in ts if t not in realized)))
        print("COUNTEREXAMPLE masks with bit 0 = element 1:", f, flush=True)
        print("Missing traces (probe,trace):", missing, flush=True)
        raise SystemExit
    return counts, sh

def original_probe(counts, sh, ok):
    score = np.where(ok, np.exp2(-np.minimum(counts,40)/5), 0).sum(axis=1)
    return int(np.argmin(np.where(sh, score, np.inf)))

# Rebuild the previous depth-five frontier without relying on persistent files.
# Its high-width nodes have already been checked on all probes in the census.
seeds = defaultdict(list)
frontier = Counter()
def replay(a,cells,path):
    if len(path) == 5 and np.count_nonzero(ranks[a] == 5) > 214:
        frontier["above_214_by_layer"] += 1
        return
    w,g,p = match(a)
    if len(path) == 5:
        frontier[w] += 1
        if 211 <= w <= 214:
            seeds[w].append((a,cells,path))
        return
    if w <= 210:
        return
    A = extract(a,g.T.tocsr(),p)
    counts,sh = check(A)
    ok = reps(cells)
    i = original_probe(counts,sh,ok)
    s = int(P[i])
    for t in T[i,ok[i]].tolist():
        replay(a[(a&s)!=t],split(cells,s,t),path+((s,t),))

replay(root,(M,U^M),())
assert sum(frontier.values()) == 81925
assert [len(seeds[w]) for w in range(211,215)] == [1536,3418,4531,3960]
print("Rebuilt all 81925 depth-five nodes; seeds by exact starting width:",
      {w:len(v) for w,v in seeds.items()}, "seconds", round(time.monotonic()-start,1),
      flush=True)

# Search the tightest seeds exhaustively. At width 211 try both extremal
# maximum antichains from the same matching. Prefer a probe shattered even by
# their intersection. This ONLY orders the search: rejection still requires
# checking every symmetry-representative child by exact Dilworth matching.
for initial in range(211,215):
    nodes,prunes,heights = Counter(),Counter(),Counter()
    common_probe,closed,direct = 0,0,0
    for a0,c0,path in seeds[initial]:
        stack = [(a0,c0,0)]
        deepest = 0
        while stack and time.monotonic()-start < 275:
            a,c,depth = stack.pop()
            deepest = max(deepest,depth)
            w,g,p = match(a)
            nodes[depth] += 1
            if w <= 210:
                prunes[w] += 1
                continue
            A = extract(a,g.T.tocsr(),p)
            counts,sh = check(A)
            heights[int(sh.sum())] += 1
            ok = reps(c)
            i = None
            if w == 211:
                q = np.full_like(p,-1)
                matched = np.flatnonzero(p >= 0)
                q[p[matched]] = matched
                B = extract(a,g,q)
                if not np.array_equal(A,B):
                    check(B)
                shared = np.intersect1d(A,B,assume_unique=True)
                choices = trace_counts(shared).all(axis=1)
                if choices.any():
                    common_probe += 1
                    i = int(np.argmin(np.where(choices,ok.sum(axis=1),100)))
            if i is None:
                i = original_probe(counts,sh,ok)
            s = int(P[i])
            stack.extend((a[(a&s)!=t],split(c,s,t),depth+1)
                         for t in T[i,ok[i]].tolist())
        if stack:
            print("Cutoff inside seed",path,"pending subtrees",len(stack),flush=True)
            break
        closed += 1
        direct += int(deepest == 1)
    print("Initial width",initial,"fully excluded",closed,"of",len(seeds[initial]),
          "excluded after just one additional probe",direct,
          "visited by relative depth",sorted(nodes.items()),
          "width-pruned",sum(prunes.values()),"tight common-probe splits",common_probe,
          "shattered range", (min(heights),max(heights)) if heights else None,
          "elapsed",round(time.monotonic()-start,1),flush=True)
    if closed < len(seeds[initial]):
        break
```
