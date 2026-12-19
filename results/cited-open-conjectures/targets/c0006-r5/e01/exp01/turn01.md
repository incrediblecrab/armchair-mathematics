```python
from itertools import combinations, permutations, islice
from collections import Counter
from time import monotonic
import random
import numpy as np
from pysat.solvers import Minisat22
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

N = 25
cap = (4, 3, 3, 3, 3, 3, 3, 3)
red = np.array([[(a-b) % 8 in (1, 4, 7) for b in range(8)] for a in range(8)])
assert not any(red[a,b] and red[b,c] and red[a,c] for a,b,c in combinations(range(8),3))
blue = (~red).tolist()
rng = random.Random(413)
print("multiplicities", cap, "red triangles on types: 0", flush=True)

# A cut with six vertices on the left completely blue to five on the
# right forces AP11 regardless of either side's internal order.
shape = tuple(x+1 for x in cap)
grid = np.indices(shape, dtype=np.int16).reshape(8,-1)
bad = np.zeros(grid.shape[1], dtype=bool)
rect = set()
for mask in range(1,256):
    A = tuple(a for a in range(8) if mask >> a & 1)
    B = tuple(b for b in range(8) if all(blue[a][b] for a in A))
    if not B:
        continue
    A = tuple(a for a in range(8) if all(blue[a][b] for b in B))
    rect.add((A,B))
for A,B in rect:
    bad |= (grid[list(A)].sum(axis=0) >= 6) & (
        sum(cap[t] for t in B) - grid[list(B)].sum(axis=0) >= 5)
safe = (~bad).reshape(shape)
reach = np.zeros(shape, dtype=bool)
reach[(0,)*8] = True
for _ in range(N):
    old = reach.copy()
    for t in range(8):
        s = [slice(None)]*8
        s[t] = slice(1,None)
        p = s.copy()
        p[t] = slice(None,-1)
        reach[tuple(s)] |= old[tuple(p)] & safe[tuple(s)]
print("biclique-cut test: maximal rectangles", len(rect),
      "forbidden count vectors", int(bad.sum()), "/", bad.size,
      "reachable by depth", np.bincount(grid.sum(axis=0)[reach.ravel()],
                                         minlength=N+1).tolist(), flush=True)

# Exact longest path for batches. Upon arrival at the right endpoint,
# the next edge moves the left endpoint inward; conversely on arrival
# at the left endpoint. Column/row maxima range only over blue edges.
def batch_longest(words):
    m = len(words)
    row = np.zeros((N,m), dtype=np.int8)
    col = np.zeros_like(row)
    best = np.ones(m, dtype=np.int8)
    for d in range(1,N):
        ii = np.arange(N-d)
        jj = ii+d
        ok = ~red[words[:,ii], words[:,jj]].T
        a = np.where(ok, np.maximum(2, 1+col[jj]), 0)
        b = np.where(ok, np.maximum(2, 1+row[ii]), 0)
        np.maximum.at(row, ii, a)
        np.maximum.at(col, jj, b)
        best = np.maximum(best, a.max(axis=0))
    return best

best = 26
bestw = None
def record(w,v,source):
    global best,bestw
    if v < best:
        best,bestw = v,tuple(map(int,w))
        print("new best", source, v, ''.join(map(str,bestw)), flush=True)

# Baseline only: all block orders, identifying only type negation.
orders = (p for p in permutations(range(8)) if p.index(1) < p.index(7))
hist = Counter()
while batch := list(islice(orders,512)):
    words = np.array([[t for t in p for _ in range(cap[t])] for p in batch],
                     dtype=np.uint8)
    vals = batch_longest(words)
    hist.update(map(int,vals))
    i = vals.argmin()
    record(words[i],int(vals[i]),"block")
print("block-order exact histogram (multiplicity two per representative)",
      sorted(hist.items()), flush=True)

# Unrestricted type order: SAT models with exactly the specified counts.
# Edge variables denote red, so a cut is positive on the ten path edges.
pool = IDPool()
X = [[pool.id(('x',i,t)) for t in range(8)] for i in range(N)]
E = {(i,j):pool.id(('e',i,j)) for i,j in combinations(range(N),2)}
sat = Minisat22()
for x in X:
    sat.add_clause(x)
    for a,b in combinations(x,2):
        sat.add_clause([-a,-b])
for t in range(8):
    cn = CardEnc.equals([X[i][t] for i in range(N)],bound=cap[t],
                        vpool=pool,encoding=EncType.seqcounter)
    sat.append_formula(cn.clauses)
for (i,j),e in E.items():
    for t in range(8):
        sat.add_clause([-X[i][t],-e]+[X[j][u] for u in range(8) if not blue[t][u]])
        sat.add_clause([-X[i][t], e]+[X[j][u] for u in range(8) if blue[t][u]])
for i in range(N):
    sat.add_clause([-X[i][7]]+[X[j][1] for j in range(i)])

def separate(w):
    A = [[0]*N for _ in w]
    B = [[0]*N for _ in w]
    roots = []
    longest = 1
    for d in range(1,N):
        for i in range(N-d):
            j = i+d
            if blue[w[i]][w[j]]:
                A[i][j] = max(2,1+max((B[h][j] for h in range(i+1,j)),default=0))
                B[i][j] = max(2,1+max(A[i][i+1:j],default=0))
                longest = max(longest,A[i][j])
                if A[i][j] >= 11:
                    roots.append((i,j))
    cuts = set()
    for start in roots:
        for _ in range(3):
            i,j = start
            path = [E[i,j]]
            for rem in range(10,1,-1):
                if rem % 2 == 0:
                    i = rng.choice([h for h in range(i+1,j) if B[h][j]>=rem])
                else:
                    j = rng.choice([h for h in range(i+1,j) if A[i][h]>=rem])
                path.append(E[i,j])
            cuts.add(tuple(path))
    return longest,cuts

deadline = monotonic()+100
models = ncuts = 0
shist = Counter()
status = "budget reached"
while monotonic()<deadline and best>10:
    sat.conf_budget(2000)
    ans = sat.solve_limited()
    if ans is None:
        continue
    if not ans:
        status = "UNSAT on unrestricted family"
        break
    pos = set(v for v in sat.get_model() if v>0)
    w = tuple(next(t for t,x in enumerate(xs) if x in pos) for xs in X)
    v,cuts = separate(w)
    shist[v] += 1
    record(w,v,"unrestricted SAT")
    models += 1
    if not cuts:
        status = "witness"
        break
    for cut in cuts:
        sat.add_clause(list(cut))
    ncuts += len(cuts)
print("unrestricted SAT:", status, "models",models,"cuts",ncuts,
      "exact longest-AP histogram",sorted(shist.items()),flush=True)
sat.delete()

# Independent check straight from the labelled path on each 11-subset.
w = np.array(bestw)
path = [0,10,1,9,2,8,3,7,4,6,5]
subsets = combinations(range(N),11)
count = 0
first = None
while chunk := list(islice(subsets,12000)):
    S = np.array(chunk,dtype=np.uint8)
    q = w[S[:,path]]
    ok = ~red[q[:,:-1],q[:,1:]].any(axis=1)
    count += int(ok.sum())
    if first is None and ok.any():
        first = (S[np.flatnonzero(ok)[0],path]+1).tolist()
tri = sum(bool(red[w[a],w[b]] and red[w[b],w[c]] and red[w[c],w[a]])
          for a,b,c in combinations(range(N),3))
print("best word", ''.join(map(str,bestw)), "longest blue AP",best,
      "red triangles",tri,"blue AP11 subsets",count,
      "first AP11 in traversal order (1-based)",first,flush=True)
assert tri == 0 and (count == 0) == (best <= 10)
```
