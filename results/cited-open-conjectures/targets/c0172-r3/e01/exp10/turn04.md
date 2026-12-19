```python
from itertools import combinations, product
from collections import Counter
from pysat.solvers import Solver

P = set(range(4))

# Exact boundary relation without requiring the inner pole to get any
# particular colors from this sector: it has other neighbors in the core.
for k in (3, 4):
    edges = list(zip(range(k-1), range(1, k)))
    edges += [(p, i) for p in (k,k+1) for i in range(k)]
    required = [k+1, *range(1,k-1)]
    counts = {False: Counter(), True: Counter()}
    for c in product(range(4), repeat=k+2):
        x,y,p = c[0],c[k-1],c[k]
        if p in (x,y):
            continue
        if not all(len({c[b if a==v else a] for a,b in edges if v in (a,b)}) >= 3
                   for v in required):
            continue
        counts[False][p,x,y] += 1
        if all(c[a]!=c[b] for a,b in edges):
            counts[True][p,x,y] += 1
    for proper in (False,True):
        for equal in (True,False):
            hist = Counter(counts[proper][p,x,y] for p,x,y in product(range(4),repeat=3)
                           if p not in (x,y) and (x==y)==equal)
            print("sector",k,"proper",proper,"equal ends",equal,
                  "extension count -> number of triples",sorted(hist.items()))

# This is the only core condition needed by the extension: proper
# triangular faces, and distinct endpoints in the unique short sector.
# The latter inequality can be imposed by drawing one edge in the
# exterior of the as-yet unguarded, uncollared core before 4-coloring it.
face_cases = 0
for a,b,d in product(range(4),repeat=3):
    if len({a,b,d})!=3:
        continue
    h, = P-{a,b,d}
    K = (a,b,d,h)
    assert all(len(set(K[:i]+K[i+1:]))==3 for i in range(4))
    face_cases += 1
print("ordered guarded-face cases certifying all four vertices:",face_cases)

# Independent full-graph decision check on the 26-vertex disk. No core,
# sector, or guard constraints are assumed by the unrestricted query.
faces = []
for k in range(4):
    faces.append((4+k,4+(k+1)%4,8))
for k in range(4):
    j=(k+1)%4
    faces.extend(((k,j,4+j),(k,4+k,4+j)))
edges = set()
def edge(a,b):
    edges.add(tuple(sorted((a,b))))
for h,f in enumerate(faces,9):
    for a,b in combinations((*f,h),2):
        edge(a,b)
for path,p,t in [((0,21,2),1,22),((2,23,24,0),3,25)]:
    for a,b in zip(path,path[1:]):
        edge(a,b)
    for a in path:
        edge(a,p)
        edge(a,t)
N = [set() for _ in range(26)]
for a,b in edges:
    N[a].add(b)
    N[b].add(a)

def var(v,a):
    return 4*v+a+1
base = []
for v,nb in enumerate(N):
    base.append([var(v,a) for a in P])
    base.extend([-var(v,a),-var(v,b)] for a,b in combinations(P,2))
    need = min(len(nb),3)
    if need:
        for insufficient in combinations(P,need-1):
            base.append([var(w,a) for w in nb for a in P-set(insufficient)])
proper_edges = [[-var(v,a),-var(w,a)] for v,w in edges for a in P]
literal = (3,1,0,1,2,3,2,3,0)
witness = (3,1,0,1,0,2,3,2,1,3,0,0,3,0,1,2,0,3,1,2,3,2,1,0,2,1)
for name,extra,pins in (("paper definition",[],()),
                        ("proper",proper_edges,()),
                        ("only literal core pinned",[],literal),
                        ("entire explicit witness pinned",[],witness)):
    with Solver(name="g3",bootstrap_with=base+extra) as s:
        ok=s.solve(assumptions=[var(v,a) for v,a in enumerate(pins)])
        print("26-vertex disk:", name, "SAT" if ok else "UNSAT")
print("witness: (degree, number of colors on open neighborhood) -> vertex count",
      sorted(Counter((len(nb),len({witness[w] for w in nb})) for nb in N).items()))
```
