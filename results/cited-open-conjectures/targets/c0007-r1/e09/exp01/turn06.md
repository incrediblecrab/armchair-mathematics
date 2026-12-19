```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import defaultdict, Counter
from functools import lru_cache
from time import monotonic
import numpy as np
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Two different tight red pairs in B can force two 12-vertex sets T1,T2
# in the same 18-vertex A. Compute a certified lower bound on e(A) for
# each overlap size, retaining the actual common ORDERED induced graph.
start = monotonic()
P = list(combinations(range(12), 2))
idx = {p:i for i,p in enumerate(P)}
edge = {p:i+1 for i,p in enumerate(P)}
cs = [[edge[p] for p in combinations(s,2)] for s in combinations(range(12),3)]
for a,b,c,d,e,f in combinations(range(12),6):
    cs.append([-edge[p] for p in ((a,f),(b,f),(b,e),(c,e),(c,d))])

def rup(clauses, proof):
    with Solver(name="m22", bootstrap_with=clauses) as ck:
        if not ck.propagate()[0]:
            return 0
        count = 0
        for line in proof:
            if line.startswith("d"):
                continue
            c = list(map(int,line.split()))
            assert c.pop() == 0
            assert not ck.propagate(assumptions=[-u for u in c])[0], ("non-RUP",count)
            count += 1
            if not c:
                return count
            ck.add_clause(c)
        assert not ck.propagate()[0], "no checked contradiction"
        return count

catalogue, blocks = [], []
with Solver(name="g4", bootstrap_with=cs) as sol:
    while sol.solve():
        m = set(sol.get_model())
        row = tuple(edge[p] in m for p in P)
        catalogue.append(row)
        block = [-edge[p] if row[i] else edge[p] for i,p in enumerate(P)]
        blocks.append(block)
        sol.add_clause(block)
with Solver(name="g4", bootstrap_with=cs+blocks, with_proof=True) as sol:
    assert not sol.solve()
    print("ordered T catalogue", dict(Counter(map(sum,catalogue))),
          "completeness RUP additions", rup(cs+blocks,sol.get_proof()), flush=True)

M = np.array(catalogue, dtype=np.uint64)
sizes = M.sum(axis=1).tolist()
atlas = nx.graph_atlas_g()

# Encode the unordered red graph on either exclusive part (at most six
# vertices). All labelled masks of each triangle-free type are generated.
@lru_cache(None)
def types(n):
    ps = list(combinations(range(n),2))
    ii = {p:k for k,p in enumerate(ps)}
    table = np.full(1<<len(ps), -1, dtype=np.int16)
    reps = {}
    for G in atlas:
        if len(G)!=n or any(nx.triangles(G).values()):
            continue
        r = len(reps)
        reps[r] = tuple(G.edges())
        for perm in permutations(range(n)):
            mask = sum(1<<ii[tuple(sorted((perm[i],perm[j])))] for i,j in G.edges())
            table[mask] = r
    return table,reps

proof_steps = Counter()
@lru_cache(None)
def cross_cost(n,l,r):
    # For every red edge of L and every red edge of R, one of the four
    # crossing edges must be blue; otherwise A contains a red K4.
    # This computes the exact minimum for these rectangle constraints only.
    if r<l:
        return cross_cost(n,r,l)
    reps = types(n)[1]
    rects = [[1+i*n+j for i in p for j in q] for p in reps[l] for q in reps[r]]
    if not rects:
        return 0
    xs = list(range(1,n*n+1))
    def bounded(k):
        return rects+CardEnc.atmost(xs,bound=k,top_id=n*n,
                                    encoding=EncType.seqcounter).clauses
    lo,hi = -1,n*n
    while hi-lo>1:
        k=(hi+lo)//2
        with Solver(name="g4",bootstrap_with=bounded(k)) as sol:
            if sol.solve():
                hi=k
            else:
                lo=k
    clauses=bounded(hi-1)
    with Solver(name="g4",bootstrap_with=clauses,with_proof=True) as sol:
        assert not sol.solve()
        proof_steps[n]+=rup(clauses,sol.get_proof())
    return hi

def projections(cols):
    if not cols:
        return np.zeros(len(M),dtype=np.uint64)
    powers=np.left_shift(np.uint64(1),np.arange(len(cols),dtype=np.uint64))
    return M[:,cols].T.T @ powers

bounds={}
for h in range(11,5,-1):
    n=12-h
    pcount=n*(n-1)//2
    table,reps=types(n)
    groups=defaultdict(set)
    for H in combinations(range(12),h):
        L=tuple(v for v in range(12) if v not in H)
        common=projections([idx[p] for p in combinations(H,2)])
        excl_blue=projections([idx[p] for p in combinations(L,2)])
        excl_type=table[(excl_blue ^ np.uint64((1<<pcount)-1)).astype(np.int32)]
        assert excl_type.min()>=0
        for key,z,t in zip(common.tolist(),sizes,excl_type.tolist()):
            groups[key].add((z,t))
    # |D|=18-|T1 union T2|=h-6. All vertices of A have internal
    # blue degree >=5; otherwise their red neighbourhood in A has at
    # least 13 vertices and must contain a red triangle or a blue AP6.
    d=h-6
    dc=5*d-d*(d-1)//2
    best={}
    checked_pairs=0
    for H,records in groups.items():
        eh=H.bit_count()
        for (z,l),(w,r) in combinations_with_replacement(sorted(records),2):
            k=(z,w)
            base=z+w-eh+dc
            if base>=best.get(k,1000):
                continue
            val=base+cross_cost(n,l,r)
            checked_pairs+=1
            best[k]=min(best.get(k,1000),val)
    bounds[h]=best
    print("overlap",h,"ordered common masks",len(groups),
          "e(A) lower bounds by (e(T1),e(T2))",best,
          "evaluated pairs",checked_pairs,"elapsed",round(monotonic()-start,1),flush=True)

print("rectangle minimum RUP additions",dict(proof_steps),flush=True)
for a in (58,59,60,61):
    print("e(A)",a,"permitted distinct-T overlap sizes",
          {k:[h for h in sorted(bounds) if bounds[h].get(k,1000)<=a]
           for k in ((37,37),(37,38),(38,38))},flush=True)
```
