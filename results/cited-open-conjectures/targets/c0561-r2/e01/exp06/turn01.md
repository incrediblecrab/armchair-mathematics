```python
from itertools import product, combinations_with_replacement
from math import comb, prod
from collections import Counter
from time import monotonic
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

# Search ALL unions of count-vector orbits, not just those expressible by
# one particular threshold rule. A branch removes an entire trace window.
def search(m, d, budget):
    stop = monotonic() + budget
    n, k = sum(m), len(m)
    target = comb(n, d)
    V = list(product(*(range(a + 1) for a in m)))
    N = len(V)
    idx = {v: i for i, v in enumerate(V)}
    w = [prod(comb(a, b) for a, b in zip(m, v)) for v in V]
    assert sum(w) == 1 << n
    good = [sum(min(b, a-b) for a, b in zip(m, v)) <= d for v in V]
    allowed = sum(1 << i for i in range(N) if good[i])

    # Exact maximum-weight antichain via weighted bipartite Dilworth.
    # L_v reaches R_u by infinite arcs iff v < u componentwise.
    src, sink = 2*N, 2*N+1
    ii, jj = [], []
    for i, v in enumerate(V):
        for j in range(k):
            if v[j] < m[j]:
                u = idx[v[:j] + (v[j]+1,) + v[j+1:]]
                ii.extend((i, N+i))
                jj.extend((N+u, N+u))
    inf = (1 << n) + 1
    fixed = len(ii)
    ii.extend([src]*N + list(range(N, 2*N)))
    jj.extend(list(range(N)) + [sink]*N)
    ii, jj = np.array(ii), np.array(jj)
    data = np.full(fixed + 2*N, inf, dtype=np.int32)

    def max_ac(P):
        weights = [x if (P >> i) & 1 else 0 for i, x in enumerate(w)]
        data[fixed:fixed+N] = data[fixed+N:] = weights
        cap = csr_matrix((data, (ii, jj)), shape=(2*N+2, 2*N+2))
        flow = maximum_flow(cap, src, sink)
        val = sum(weights) - int(flow.flow_value)
        if val <= target:
            return val, 0
        residual = cap - flow.flow
        residual.eliminate_zeros()
        reach = set(map(int, breadth_first_order(residual, src, return_predecessors=False)))
        A = [i for i in range(N) if weights[i] and i in reach and N+i not in reach]
        assert sum(w[i] for i in A) == val
        assert all(not all(x <= y for x,y in zip(V[i],V[j]))
                   for i in A for j in A if i != j)
        return val, sum(1 << i for i in A)

    # Every trace with count vector t is realizable iff a selected orbit
    # falls in [t,t+m-s]. Precompute these exact boxes as integer bitsets.
    intervals = {}
    for j,a in enumerate(m):
        for lo in range(a+1):
            b = 0
            for hi in range(lo,a+1):
                b |= sum(1 << i for i,v in enumerate(V) if v[j] == hi)
                intervals[j,lo,hi] = b

    def window(s,t):
        b = allowed
        for j in range(k):
            b &= intervals[j,t[j],t[j]+m[j]-s[j]]
        return b

    probes = []
    for s in V:
        if sum(s) != d+1:
            continue
        boxes = {window(s,t) for t in product(*(range(x+1) for x in s))}
        if 0 in boxes:
            continue  # Permanently missing, even before selecting an antichain.
        minimal = []
        for b in sorted(boxes, key=lambda x:(x.bit_count(),x)):
            if not any((a & b) == a for a in minimal):
                minimal.append(b)
        probes.append((s, minimal))
    probes.sort(key=lambda p: len(p[1]))
    memo = set()
    nodes = splits = 0
    root = witness = None

    def visit(P):
        nonlocal nodes, splits, root, witness
        if monotonic() > stop:
            raise TimeoutError
        if P in memo:
            return None
        nodes += 1
        val, A = max_ac(P)
        if nodes == 1:
            root = val
        if val > target:
            best = None
            for s, boxes in probes:
                if not all(A & b for b in boxes):
                    continue
                if nodes == 1 and witness is None:
                    witness = (s, [V[i] for i in range(N) if A >> i & 1])
                dels = sorted({P & b for b in boxes}, key=lambda x:(x.bit_count(),x))
                small = []
                for b in dels:
                    if not any((a & b) == a for a in small):
                        small.append(b)
                key = (len(small), -min((b & A).bit_count() for b in small))
                if best is None or key < best[0]:
                    best = (key, small)
            if best is None:
                F = [V[i] for i in range(N) if A >> i & 1]
                cert = []
                for s in V:
                    if sum(s) == d+1:
                        t = next(t for t in product(*(range(x+1) for x in s))
                                 if not any(all(tj <= fj <= tj+aj-sj
                                                for tj,fj,aj,sj in zip(t,f,m,s)) for f in F))
                        cert.append((s,t))
                return (m,d,val,target,F,cert)
            splits += 1
            for b in best[1]:
                ans = visit(P & ~b)
                if ans is not None:
                    return ans
        memo.add(P)
        return None

    try:
        ans = visit(allowed)
        status = "COUNTEREXAMPLE" if ans is not None else "exact maximum = bound"
    except TimeoutError:
        ans, status = None, "unfinished"
    return status, root, nodes, splits, ans, witness

def jobs():
    # Balanced/imbalanced overlaps, nine-cell tables, incompatible shifts,
    # and two distinguished markers plus two exchangeable blocks.
    priority = [(3,3,4),(2,2,6),(1,1,4,4),(2,2,3,3),(1,2,3,4),
                (3,4,5),(2,2,8),(1,1,4,6),(3,3,3,3),(2,3,3,4),
                (4,4,6),(2,2,10),(1,1,5,7),(4,5,7),(3,6,7),
                (5,6,7),(2,7,9),(1,1,7,9),(3,3,4,8)]
    for m in priority:
        for d in sorted({4,(sum(m)-2)//2}, reverse=True):
            yield m,d
    for n in range(10,17):
        for k in (2,3,4):
            for m in combinations_with_replacement(range(1,n), k):
                if sum(m) != n or (k == 4 and m[:2] != (1,1)):
                    continue
                for d in range(4,(n-2)//2+1):
                    yield m,d

start = monotonic()
seen, stats, details = set(), Counter(), {}
maxexample = None
for m,d in jobs():
    if monotonic()-start > 240:
        break
    if (m,d) in seen or sorted(m) in ([6,6,6],[2,8,8]):
        continue
    seen.add((m,d))
    status, root, nodes, splits, ans, wit = search(m,d,1.8)
    kind = (sum(m),d,status)
    stats[kind] += 1
    det = details.setdefault((sum(m),d),[0,0,0])
    det[0] += nodes
    det[1] += splits
    det[2] += int(root is not None and root > comb(sum(m),d))
    if len(seen) <= 23:
        print("case",m,d,status,"bound",comb(sum(m),d),"orbit-pruned optimum",root,
              "nodes",nodes,"splits",splits,flush=True)
    if wit is not None and status == "exact maximum = bound":
        if maxexample is None or (len(wit[1]),m) < maxexample[0]:
            maxexample = ((len(wit[1]),m),m,d,root,wit)
    if ans is not None:
        print("CERTIFIED COUNTEREXAMPLE (capacities,d,size,bound,orbits,missing windows):",ans)
        break
print("completed batch; cases",len(seen))
for nd in sorted(details):
    print("n,d",nd,"at bound",stats[nd+("exact maximum = bound",)],
          "unfinished",stats[nd+("unfinished",)],"nodes/splits/roots above bound",details[nd])
print("illustrative rejected optimum (key,m,d,size,(shattered s,orbits)):",maxexample)
```
