```python
from collections import Counter
from itertools import combinations_with_replacement
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, hstack, csr_matrix

# Optimize over ALL false bases with 13 disjoint sensitive blocks:
# minimize total width, then lexicographically minimize the sorted widths.
# Every resulting row is minimal, so every proper subset K of it is false.
#
# Move the base by nonempty K inside a width-d row. Call another row B
# dead if f(K union A)=0 for EVERY subset A of B, including B itself.
# With no dead row, keep a true subblock of each other row and shorten the
# donor by K, improving total width. With exactly one dead row of width b,
# give it K: its new endpoint is the old true endpoint of B. Total width
# does not increase. If b>d-|K|, the sorted width vector strictly improves
# (the new smaller width d-|K| is below both old widths).
# Hence #dead >= 1 and #dead + #dead_of_width_at_most_(d-|K|) >= 2.
# These conditions do not assume any symmetry of the function.

def capacity(ws):
    c = Counter(ws)
    if c[1] > 2:
        return False
    # For single-bit K every dead row spends one sensitivity incidence at
    # its old true endpoint. A donor coordinate with just one dead row
    # must use an incidence from a strictly smaller width. Upper-bound
    # the number of such coordinates by greedy threshold matching.
    spare = matched = total = 0
    for d in range(2,7):
        spare += (7-d)*c[d-1]
        demand = d*c[d]
        u = min(spare,demand)
        matched += u
        spare -= u
        total += demand
    return 2*total-matched <= sum(6-w for w in ws)

def test(ws, support, radius):
    c = Counter(ws)
    kinds = [(d,k) for d in sorted(c) for k in range(1,d+1)]
    V = [()]
    for l in range(1,support+1):
        for v in combinations_with_replacement(kinds,l):
            if l>2 and sum(k for d,k in v)>radius:
                continue
            if not (Counter(d for d,k in v)-c):
                V.append(v)
    ids = {v:i for i,v in enumerate(V)}
    # p[v] is an orbit AVERAGE, not an invariant truth value.
    bounds = [(0,1)]*len(V)
    bounds[0] = (0,0)
    for d,k in kinds:
        bounds[ids[((d,k),)]] = (int(k==d),)*2
    R,C,A,b = [],[],[],[]
    def le(terms,rhs):
        for i,a in terms:
            R.append(len(b)); C.append(i); A.append(a)
        b.append(rhs)
    for d,k in kinds:
        if k==d:
            continue
        dead, weighted = [],[]
        for w,m in c.items():
            mult = m-int(w==d)
            if not mult:
                continue
            z = len(bounds)
            bounds.append((0,1))
            for a in range(1,w+1):
                u = ids[tuple(sorted(((d,k),(w,a))))]
                # A random a-subset in the marked other row cannot be
                # true when this entire row is dead.
                le([(z,1),(u,1)],1)
            dead.append((z,-mult))
            weighted.append((z,-mult*(1+int(w<=d-k))))
        le(dead,-1)
        le(weighted,-2)
    edges = {}
    for i,v in enumerate(V):
        nbr = Counter()
        for w,m in (c-Counter(d for d,k in v)).items():
            u = tuple(sorted(v+((w,1),)))
            if u in ids:
                nbr[ids[u]] += m*w
        for (d,k),m in Counter(v).items():
            rem = list(v)
            rem.remove((d,k))
            for a,num in [(k-1,k),(k+1,d-k)]:
                if num:
                    u = tuple(sorted(rem+([(d,a)] if a else [])))
                    if u in ids:
                        nbr[ids[u]] += m*num
        pos,neg = [(i,sum(nbr.values())-6)],[(i,2)]
        for j,num in nbr.items():
            key = tuple(sorted((i,j)))
            if key not in edges:
                z = edges[key] = len(bounds)
                bounds.append((0,1))
                le([(z,1),(i,-1)],0)
                le([(z,1),(j,-1)],0)
            z = edges[key]
            pos.append((z,-num))
            neg.extend(((j,num),(z,-num)))
        le(pos,0)
        le(neg,2)
    M = coo_matrix((A,(R,C)),shape=(len(b),len(bounds)),dtype=np.int64).tocsr()
    # Relax every inequality by t and minimize t. Accept an exclusion
    # ONLY after checking an integer Farkas separation against the box.
    N = hstack([M,csr_matrix(-np.ones((len(b),1)))],format='csr')
    r = linprog([0]*len(bounds)+[1],A_ub=N,b_ub=b,
                bounds=bounds+[(0,None)],method='highs',
                options={'time_limit':2})
    if r.status != 0:
        return 'unknown'
    if r.fun < 1e-9:
        return 'LP feasible'
    lam = np.rint(np.maximum(0,-r.ineqlin.marginals)*10**8).astype(np.int64)
    # All products and sums for the final certificate use Python integers.
    weights = [0]*len(bounds)
    rhs = 0
    for j in np.flatnonzero(lam):
        h = int(lam[j])
        rhs += h*b[j]
        for z in range(M.indptr[j],M.indptr[j+1]):
            weights[M.indices[z]] += h*int(M.data[z])
    lhs = sum(h*(lo if h>=0 else hi) for h,(lo,hi) in zip(weights,bounds))
    return 'exact exclusion' if lhs>rhs else 'uncertified'

live = [ws for ws in combinations_with_replacement(range(1,7),13) if capacity(ws)]
print('optimized profiles passing single-shift capacity:',len(live),
      'by singleton count:',dict(Counter(ws.count(1) for ws in live)),flush=True)
start = monotonic()
for support,radius in [(2,0),(3,6),(4,7),(5,8)]:
    tally,rest = Counter(),[]
    for idx,ws in enumerate(live):
        if monotonic()-start > 235:
            rest.extend(live[idx:])
            break
        outcome = test(ws,support,radius)
        tally[outcome] += 1
        if outcome != 'exact exclusion':
            rest.append(ws)
    live = rest
    print('support',support,'outcomes',dict(tally),'left',len(live),
          'by singleton count',dict(Counter(ws.count(1) for ws in live)),flush=True)
    if not live or monotonic()-start > 235:
        break
print('first surviving multiplicity vectors:',
      [tuple(ws.count(w) for w in range(1,7)) for ws in live[:25]])
```
