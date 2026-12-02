```python
import ctypes.util, importlib.util, itertools, json, pathlib, shutil, tempfile
from collections import Counter
import numpy as np

work = pathlib.Path(tempfile.mkdtemp(prefix="hive8audit_", dir=".")).resolve()
print("audit directory:", work, flush=True)
print("solver availability:",
      {x: bool(importlib.util.find_spec(x)) for x in ("z3", "islpy", "pysat", "ortools")},
      {x: ctypes.util.find_library(x) for x in ("z3", "isl")},
      {x: shutil.which(x) for x in ("z3", "cvc5", "isl", "scip")}, flush=True)

# Generate displacement clauses on an exactly enumerable cost-13 slice:
# nu = lambda + mu - e_1 + e_8. This does not impose a partition-size bound.
V = [(i,j) for j in range(9) for i in range(j+1)]
ix = {v:k for k,v in enumerate(V)}
inter = [ix[i,j] for i,j in V if 0 < i < j < 8]
rows = []
for (a,b),(c,d) in [((1,0),(1,1)), ((1,1),(0,1)), ((0,1),(-1,0))]:
    for i,j in V:
        p = [(i+a,j+b),(i+c,j+d),(i,j),(i+a+c,j+b+d)]
        if all(v in ix for v in p):
            row = [0]*45
            for v,w in zip(p,(1,1,-1,-1)):
                row[ix[v]] = w
            rows.append(row)
D = np.array(rows,dtype=np.int32)
A = D[:,inter]
assert A.shape == (84,21)

# After skew rows 1,...,j exactly one of the first j letters (counted
# with multiplicity) is missing from their prescribed content, for j<8.
# Its label either stays missing in the next row or is replaced by j+1.
# Thus these 64 arrays include EVERY integral hive at this boundary;
# the remaining test consists of all 84 rhombus inequalities.
Z = []
for mask in range(64):
    missing = [0,1]
    for j in range(2,8):
        missing.append(j if mask & (1 << (j-2)) else missing[-1])
    Z.append([int(1 <= j <= 7 and i >= missing[j]) for i,j in V])
Z = np.array(Z,dtype=np.int32)
assert len({tuple(z) for z in Z[:,inter]}) == 64
slack_correction = -Z @ D.T
def part(mask, gap):
    return tuple(gap*sum((mask >> k)&1 for k in range(i,7)) for i in range(8))
def cost(p):
    return sum(len(g)*(len(g)-1)//2 for _,gg in itertools.groupby(p) for g in [list(gg)])
def fiber(a,b,gap):
    l,m = part(a,gap),part(b,gap)
    n = tuple(x+y-(i==0)+(i==7) for i,(x,y) in enumerate(zip(l,m)))
    L,M = [0,*itertools.accumulate(l)],[0,*itertools.accumulate(m)]
    cartan = np.array([L[j]+M[i] for i,j in V],dtype=np.int32)
    slacks = (D @ cartan) + slack_correction
    feasible = tuple(map(int,np.flatnonzero(np.min(slacks,axis=1)>=0)))
    return (l,m,n),cartan,slacks,feasible

# A zero first gap of lambda gives nu_2=lambda_1+mu_2, a tight
# Weyl inequality; likewise for mu, and dually for the last gaps.
masks = [a for a in range(128) if a & 65 == 65]
hist = Counter()
clauses = []
thresholds = []
small = []
witness = None
covered = 0
for a,b in itertools.combinations_with_replacement(masks,2):
    B,h0,S,F = fiber(a,b,1)
    costs = tuple(map(cost,B))
    if sum(costs)!=13 or max(costs)>9:
        continue
    _,_,_,Fbig = fiber(a,b,4)
    # The correction to any Cartan slack has absolute value <=2;
    # gap four thus tests the eventual, largest feasible set. Feasibility
    # is monotone in each positive gap, so equality covers arbitrary gaps.
    assert F == Fbig and np.max(np.abs(slack_correction)) <= 2
    hist[len(F)] += 1
    if len(F)<4:
        small.append(dict(masks=[a,b],boundary=B,costs=costs,feasible=F))
        continue
    if witness is None or len(F)<witness["count"]:
        witness=dict(masks=[a,b],boundary=B,costs=costs,count=len(F),feasible=F)
    for k in F:
        if any(np.all(S[k]>=t) for t in thresholds):
            covered += 1
            continue
        choices = []
        for j in F:
            if j==k: continue
            u = Z[k,inter]-Z[j,inter]
            t = np.maximum(0,-(A@u))
            choices.append((j,u,t))
        # Greedily minimize the support and sum of the joint threshold.
        t=np.zeros(84,dtype=np.int32)
        chosen=[]
        for _ in range(3):
            j,u,v=min(choices,key=lambda e:(np.maximum(t,e[2]).sum(),np.count_nonzero(e[1]),e[0]))
            chosen.append((j,u))
            t=np.maximum(t,v)
            choices=[e for e in choices if e[0]!=j]
        assert np.all(S[k]>=t) and len({tuple(u) for _,u in chosen})==3
        assert all(np.any(u) and np.all(t+A@u>=0) for _,u in chosen)
        thresholds.append(t)
        clauses.append(dict(source=[a,b,k],u=[u.tolist() for _,u in chosen],
                            t=[[int(r),int(t[r])] for r in np.flatnonzero(t)]))

audit=dict(slice="nu=lambda+mu-e1+e8",cost=13,vertices=V,interior_indices=inter,
           D=D.tolist(),deficits=Z.tolist(),histogram=sorted(hist.items()),
           exceptions_below_four=small,clauses=clauses)
(work/"shell13.json").write_text(json.dumps(audit,separators=(",",":")))
print("cost-13 profiles modulo input swap; exact fiber size -> profiles:", sorted(hist.items()))
print("reusable three-displacement clauses:",len(clauses),
      "additional minimal anchors already covered:",covered)
print("smallest four-or-more witness:",witness)
print("profiles below four (not yet filtered for the other Horn equalities):",
      len(small),small[:3])
if clauses:
    print("first exact clause (rhombi and interior heights in construction order):",clauses[0])
```
