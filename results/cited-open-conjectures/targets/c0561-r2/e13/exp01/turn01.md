```python
from pathlib import Path
from tempfile import mkdtemp
import sys
import time

start = time.monotonic()
work = Path(mkdtemp(prefix="five-triples-"))
engine = work / "engine.py"
engine.write_text(r'''
from itertools import product, combinations_with_replacement
from math import comb, prod
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

P = tuple(product(range(4), repeat=5))
N = len(P)
ALL = (1 << N) - 1
LIMIT = comb(15, 6)
W = np.array([prod(comb(3, a) for a in x) for x in P], dtype=np.int32)
S, T = 2*N, 2*N+1
INF = int(W.sum()) + 1

def pack(v):
    return int.from_bytes(np.packbits(v, bitorder="little").tobytes(), "little")

def unpack(m):
    return np.unpackbits(np.frombuffer(m.to_bytes(N//8, "little"), dtype=np.uint8),
                         bitorder="little").astype(bool)

coord = np.array(P)
interval = {(i,a,b): pack((coord[:,i] >= a) & (coord[:,i] <= b))
            for i in range(5) for a in range(4) for b in range(a,4)}

# S -> L_x and R_x -> T carry the profile weight. Infinite arcs R_x -> L_x
# and L_x -> R_y for grid covers x < y implement all strict comparabilities.
# Deleted vertices retain their transit arcs, so holes do not break comparisons.
row, col, cap = [], [], []
def edge(i,j,c):
    row.append(i); col.append(j); cap.append(c)
for i,x in enumerate(P):
    edge(S,i,1); edge(N+i,T,1); edge(N+i,i,INF)
    for k in range(5):
        if x[k] < 3:
            edge(i,N+i+4**(4-k),INF)
G = csr_matrix((np.array(cap,dtype=np.int32),(row,col)), shape=(T+1,T+1))
G.sort_indices()
leftpos = np.arange(G.indptr[S],G.indptr[S+1])
rightpos = G.indptr[N+1:2*N+1]-1
assert np.array_equal(G.indices[leftpos],np.arange(N))
assert np.all(G.indices[rightpos] == T)

def width(m):
    active = unpack(m)
    w = W * active
    G.data[leftpos] = w
    G.data[rightpos] = w
    flow = maximum_flow(G,S,T,method="dinic")
    value = int(w.sum()) - int(flow.flow_value)
    if value <= LIMIT:
        return value, 0
    residual = G-flow.flow
    residual.eliminate_zeros()
    reached = np.zeros(T+1,dtype=bool)
    reached[breadth_first_order(residual,S,directed=True,
                                return_predecessors=False)] = True
    chosen = active & reached[:N] & ~reached[N:2*N]
    assert int(W[chosen].sum()) == value
    return value, pack(chosen)

probes = []
for p in P:
    if sum(p) != 7:
        continue
    traces = []
    for t in product(*(range(v+1) for v in p)):
        box = ALL
        for i in range(5):
            box &= interval[i,t[i],t[i]+3-p[i]]
        traces.append((t,box))
    traces.sort(key=lambda z: min(sum(z[0]),7-sum(z[0])))
    probes.append((p,traces))

# The score only orders exhaustive branches; it is never used for pruning.
penalty = [1/(k*k) if k else 0 for k in range(N+1)]
def inspect(f):
    shattered = 0
    best, bestscore = None, float("inf")
    missing = []
    for p,traces in probes:
        score = 0.0
        for t,box in traces:
            hits = f & box
            if not hits:
                missing.append((p,t))
                break
            score += penalty[hits.bit_count()]
        else:
            shattered += 1
            if score < bestscore:
                best, bestscore = (p,traces), score
    return shattered,best,missing

def children(m,probe):
    # A child contained in another child need not be searched separately.
    ds = sorted({m & box for _,box in probe[1]}, key=lambda d:(d.bit_count(),d))
    minimal = []
    for d in ds:
        assert d
        if not any((old & d) == old for old in minimal):
            minimal.append(d)
    return [m ^ d for d in minimal]

# A descriptor (a,b,e) says that in the indicated (a,b)-fiber every
# selected profile has fifth coordinate e. Sort within and between pairs.
desc = [(a,b,e) for a in range(4) for b in range(a,4) for e in (0,3)]
def dual(q):
    a,b,e = q
    return 3-b,3-a,3-e
def canonical(r):
    return min(tuple(sorted(r)), tuple(sorted(dual(q) for q in r)))
roots = sorted({canonical(r) for r in combinations_with_replacement(desc,2)})
def rootmask(r):
    m = ALL
    for i,(a,b,e) in zip((0,2),r):
        fiber = interval[i,a,a] & interval[i+1,b,b]
        m &= ~(fiber & ~interval[4,e,e])
    return m

def certificate(f,missing):
    chosen = [P[i] for i in range(N) if (f >> i) & 1]
    assert not any(x != y and all(a <= b for a,b in zip(x,y))
                   for x in chosen for y in chosen)
    weight = sum(prod(comb(3,a) for a in x) for x in chosen)
    assert weight > LIMIT and len(missing) == len(probes)
    for p,t in missing:
        assert not any(all(b <= a <= b+3-c for a,b,c in zip(x,t,p))
                       for x in chosen)
    print("COUNTEREXAMPLE n=15 d=6; blocks are consecutive triples.",
          "Weight:",weight,"Profiles:",chosen,"Missing traces:",missing,flush=True)
''', encoding="ascii")

sys.path.insert(0,str(work))
from engine import *
import pickle
from collections import Counter

assert width(ALL)[0] == comb(15,7)
layer6 = pack(coord.sum(axis=1) == 6)
assert width(layer6)[0] == LIMIT and inspect(layer6)[0] == 0
print("Workspace:",work,"labeled probe profiles:",len(probes),
      "raw roots:",32**2,"canonical roots:",len(roots),flush=True)

stacks, seen, rootwidth, rootshat = {}, {}, {}, {}
stats = Counter()
for rid,r in enumerate(roots):
    m = rootmask(r)
    v,f = width(m)
    rootwidth[rid] = v
    if v <= LIMIT:
        stats["closed_at_root"] += 1
        continue
    ns,best,missing = inspect(f)
    if not ns:
        certificate(f,missing)
        raise SystemExit
    rootshat[rid] = ns
    stacks[rid] = children(m,best)
    seen[rid] = set()
print("Root width histogram:",sorted(Counter(rootwidth.values()).items()),
      "\nWidth-pruned roots:",stats["closed_at_root"],
      "shattered probe count range among oversized root maximizers:",
      (min(rootshat.values()),max(rootshat.values())) if rootshat else None,flush=True)

order = sorted(stacks,key=rootwidth.get)
deadline = start + 245
quantum = 64
while order and time.monotonic() < deadline:
    for rid in order:
        stack, visited = stacks[rid], seen[rid]
        for _ in range(quantum):
            if not stack or time.monotonic() >= deadline:
                break
            m = stack.pop()
            if m in visited:
                continue
            visited.add(m)
            v,f = width(m)
            stats["nonroot_width_calls"] += 1
            if v <= LIMIT:
                stats["nonroot_width_prunes"] += 1
                continue
            ns,best,missing = inspect(f)
            if not ns:
                certificate(f,missing)
                raise SystemExit
            stack.extend(children(m,best))
        if not stack:
            seen.pop(rid,None)
    order = [rid for rid in order if stacks[rid]]
    quantum = min(256,2*quantum)

unresolved = sorted(order)
print("Search counts:",dict(stats),"closed roots:",len(roots)-len(unresolved),
      "unresolved roots:",len(unresolved),flush=True)
print("Unresolved root IDs (zero-based in sorted canonical order):",unresolved,
      "\nPending nodes:",sum(map(len,stacks.values())),flush=True)
if unresolved:
    with (work / "frontier.pkl").open("xb") as out:
        pickle.dump((stacks,seen,rootwidth,rootshat,stats),out,protocol=5)
    print("Partial search only; frontier saved.",flush=True)
else:
    print("All roots excluded. The complete rank-six family attains 5005.",flush=True)
```
