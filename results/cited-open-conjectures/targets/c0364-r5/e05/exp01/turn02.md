```python
import itertools as it
import time
from collections import Counter
import numpy as np
from pysat.solvers import Solver
from pysat.formula import IDPool

n = 6
P = [(x,y) for x in range(n+1) for y in range(n+1-x)]
I = [p for p in P if min(*p,n-sum(p)) > 0]
dirs = [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def plus(a,b): return (a[0]+b[0],a[1]+b[1])
adj = {p:{plus(p,d) for d in dirs}.intersection(P) for p in P}
edges, rows = [], []
for p in P:
    for q in sorted(adj[p]):
        opp = adj[p] & adj[q]
        if p < q and len(opp)==2:
            edges.append((p,q))
            rows.append([int(a==p or a==q)-int(a in opp) for a in P])
H = np.array(rows,dtype=np.int16)
D = H[:,[P.index(p) for p in I]]
m,k = D.shape
def bits(b):
    return int.from_bytes(np.packbits(b,bitorder="little").tobytes(),"little")
def indices(b):
    while b:
        a = b & -b
        yield a.bit_length()-1
        b ^= a

# If lineality has dimension >=2, its saturated integer lattice reduces
# to a space of dimension >=2 mod 2. A binary plane forces positive
# integral slack on every row on which at least one of its vectors is odd.
V = np.array(list(it.product((-1,0,1),repeat=k)),dtype=np.int8)
V = V[np.any(V,axis=1)]
S = np.asarray(V @ D.T,dtype=np.int8)
cheap = S[np.all(S>=-1,axis=1)]
allowed = [bits(cheap[:,i]>=0) for i in range(m)]
allmoves, allrows = (1<<len(cheap))-1, (1<<m)-1
B = np.array([[(v>>i)&1 for i in range(k)] for v in range(1<<k)],dtype=np.int16)
odd = [bits(s) for s in ((B @ D.T)&1)]
survivors = set()
hist = Counter()
for a in range(1,1<<k):
    for b in range(a+1,1<<k):
        if (a^b)<b: continue   # unique a < b < a^b in each plane
        mandatory = odd[a] | odd[b]
        possible = allmoves
        for i in indices(allrows ^ mandatory):
            possible &= allowed[i]
        count = possible.bit_count()
        hist[min(count,3)] += 1
        if count<=2: survivors.add(mandatory)
assert sum(hist.values()) == ((1<<k)-1)*((1<<k)-2)//6
print("rank, coordinates, rhombi, one-sided cheap cube moves:",n,k,m,len(cheap))
print("planes by number of guaranteed moves (3 means >=3):",sorted(hist.items()))
ordered = sorted(survivors,key=lambda x:(x.bit_count(),x))
minimal = []
for e in ordered:
    if not any((f&e)==f for f in minimal): minimal.append(e)
print("surviving distinct mandatory supports, inclusion-minimal:",len(ordered),len(minimal),flush=True)

# For the surviving planes allow unbounded hive slacks. SAT variables
# distinguish thresholds 1..4 only; the top bucket has no upper bound.
cap = 4
pool = IDPool()
sol = Solver(name='g4')
def clause(*c): sol.add_clause([int(a) for a in c])
T = [[0]+[pool.id() for _ in range(cap)] for i in range(m)]
for row in T:
    for a,b in zip(row[1:],row[2:]): clause(-b,a)
for p in I:
    e = [edges.index(tuple(sorted((p,plus(p,d))))) for d in dirs]
    assert np.array_equal(H[e[0]]-H[e[3]],H[e[4]]-H[e[1]])
    assert np.array_equal(H[e[0]]-H[e[3]],H[e[2]]-H[e[5]])
    t = {s:pool.id() for s in range(1-cap,cap+1)}
    for s in range(2-cap,cap+1): clause(-t[s],t[s-1])
    for a,b in [(e[0],e[3]),(e[4],e[1]),(e[2],e[5])]:
        for u in range(cap+1):
            for j in range(cap):
                clause(*([-T[a][u]] if u else []),T[b][j+1],t[u-j])
                clause(*([-T[b][u]] if u else []),T[a][j+1],-t[j-u+1])

# A modularly independent set is rationally independent, so each rank
# cut proves that some tight row must become positive to admit a plane.
def independent(z):
    echelon = {}
    keep = []
    for i in z:
        a = D[i].astype(np.int64)%1009
        for j in sorted(echelon): a = (a-a[j]*echelon[j])%1009
        nz = np.flatnonzero(a)
        if len(nz):
            j = int(nz[0])
            echelon[j] = a*pow(int(a[j]),-1,1009)%1009
            keep.append(i)
            if len(keep)==k-1: break
    return keep

# Sort moves by small requirements; the orthant cut uses three explicit,
# distinct, feasible moves, not a heuristic count.
Q = np.maximum(0,-S)
order = np.lexsort((np.sum(Q,axis=1),np.max(Q,axis=1)))
Q = Q[order]
stats = Counter()
pending = False
start = time.monotonic()
for num,e in enumerate(minimal):
    assumptions = [T[i][1] for i in indices(e)]
    while sol.solve(assumptions=assumptions):
        model = set(sol.get_model())
        r = np.array([sum(a in model for a in row[1:]) for row in T],dtype=np.int8)
        keep = independent(np.flatnonzero(r==0))
        if len(keep)>=k-1:
            clause(*(T[i][1] for i in keep))
            stats["rank cuts"]+=1
        else:
            feasible = np.flatnonzero(np.all(Q<=r,axis=1))
            if len(feasible)<3:
                print("unresolved plane relaxation:",num,"mandatory",list(indices(e)),
                      "clipped slacks",r.tolist(),"cube moves",V[order[feasible]].tolist(),flush=True)
                pending = True
                break
            q = Q[feasible[:3]].max(axis=0)
            clause(*(-T[i][q[i]] for i in np.flatnonzero(q)))
            stats["orthant cuts"]+=1
        if time.monotonic()-start>200:
            pending = True
            print("time budget, unresolved starting at mandatory support",num,flush=True)
            break
    if pending: break
    stats["infeasible mandatory supports"]+=1
print("cuts and infeasibility:",dict(stats))
if not pending:
    print("EXACT INFEASIBLE: rank 6 lineality >=2 with at most three unit hives."
          " The pointed/one-lineality dimension >=3 branch is not covered.")
```
