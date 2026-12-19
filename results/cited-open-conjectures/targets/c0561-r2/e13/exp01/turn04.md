```python
from itertools import product, permutations, combinations
from functools import reduce
from operator import or_
from collections import Counter
from math import comb, prod
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

# Independent check of the central prune, using actual labeled traces and
# a direct strict-comparability graph rather than the grid-cover network.
P = list(product(range(4), repeat=5))
X = np.array(P, dtype=np.int8)
W = np.array([prod(comb(3,z) for z in x) for x in P], dtype=np.int32)
B = range(32)
central = [P.index(tuple(1+((h>>k)&1) for k in range(5))) for h in B]
pairs = list(combinations(range(5), 2))
orbit_sets = []
for j in central:
    orbit_sets.append([
        sum(v << (3*k) for k,v in enumerate(local))
        for local in product(*[[v for v in range(8) if v.bit_count()==z] for z in P[j]])
    ])
    assert len(orbit_sets[-1]) == 243

trace_rows = []
for i,j in pairs:
    points = [3*k+s for k in range(5) for s in range(1+int(k in (i,j)))]
    sub = [sum(1<<p for r,p in enumerate(points) if (t>>r)&1) for t in range(128)]
    probe = sub[-1]
    bit = {v:1<<t for t,v in enumerate(sub)}
    trace_rows.append([reduce(or_, (bit[a & probe] for a in fam), 0) for fam in orbit_sets])

acs = [()]
for h in B:
    acs += [c+(h,) for c in acs if all((h&k) not in (h,k) for k in c)]
assert len(acs)==7581
eligible = set()
for c in acs:
    pair_shat = False
    for (i,j),row in zip(pairs,trace_rows):
        by_trace = reduce(or_, (row[h] for h in c), 0).bit_count()==128
        mask = (1<<i)|(1<<j)
        assert by_trace == (len({h&mask for h in c})==4)
        pair_shat |= by_trace
    if not pair_shat:
        eligible.add(c)
print("Central antichains by labeled trace test:",len(acs),len(eligible),
      "eligible by size:",sorted(Counter(map(len,eligible)).items()),flush=True)

strict = np.all(X[:,None,:] <= X[None,:,:], axis=2) & ~np.eye(len(P),dtype=bool)
central_set = np.zeros(len(P),dtype=bool)
central_set[central] = True
maps = [
    [sum((((h>>perm[k])&1)^flip)<<k for k in range(5)) for h in B]
    for perm in permutations(range(5)) for flip in range(2)
]
def direct_width(c):
    js = [central[h] for h in c]
    active = ~central_set.copy()
    for j in js:
        active &= ~(strict[j,:] | strict[:,j])
    active[js] = True
    ids = np.flatnonzero(active)
    w = W[ids]
    rel = strict[np.ix_(ids,ids)]
    lo,hi = np.nonzero(rel)
    n = len(ids)
    s,t = 2*n,2*n+1
    nodes = np.arange(n)
    rows = np.concatenate((np.full(n,s),lo,n+nodes))
    cols = np.concatenate((nodes,n+hi,np.full(n,t)))
    caps = np.concatenate((w,np.full(len(lo),32769,dtype=np.int32),w))
    g = csr_matrix((caps,(rows,cols)),shape=(t+1,t+1))
    flow = maximum_flow(g,s,t,method="dinic")
    used = flow.flow[:n,n:2*n].tocoo()
    used.eliminate_zeros()
    assert np.all(used.data>0) and np.all(rel[used.row,used.col])
    assert np.all(np.asarray(used.sum(axis=0)).ravel()<=w)
    assert np.all(np.asarray(used.sum(axis=1)).ravel()<=w)
    assert int(used.sum())==int(flow.flow_value)
    # Match outgoing and incoming slots on w[x] copies of x. The resulting
    # paths are chains, so their count certifies the upper bound.
    upper = int(w.sum())-int(used.sum())
    residual = g-flow.flow
    residual.eliminate_zeros()
    reach = np.zeros(t+1,dtype=bool)
    reach[breadth_first_order(residual,s,directed=True,return_predecessors=False)] = True
    ac = np.flatnonzero(reach[:n] & ~reach[n:2*n])
    assert not np.any(rel[np.ix_(ac,ac)])
    assert int(w[ac].sum())==upper and set(js)<=set(ids[ac])
    return upper

todo = eligible.copy()
records = []
while todo:
    c = min(todo)
    orbit = {tuple(sorted(g[h] for h in c)) for g in maps}
    assert orbit<=todo
    todo -= orbit
    records.append((len(c),direct_width(c),len(orbit),c))
print("Size : orbit count, labeled count, min width, max width")
for k in sorted({r[0] for r in records}):
    rs = [r for r in records if r[0]==k]
    print(k,len(rs),sum(r[2] for r in rs),min(r[1] for r in rs),max(r[1] for r in rs))
best = max(r[1] for r in records)
print("Top distinct widths:",sorted({r[1] for r in records},reverse=True)[:6])
print("Maximum-width center orbits (size,width,multiplicity,5-bit member masks):",
      [r for r in records if r[1]==best])
layer = [a for a in range(1<<15) if a.bit_count()==6]
assert len(layer)==best==comb(15,6)
assert {a&63 for a in layer}==set(range(64))
print("Complete rank six attains",len(layer),
      "; shatters [6], and the full trace is missing on every seven-set.")
```
