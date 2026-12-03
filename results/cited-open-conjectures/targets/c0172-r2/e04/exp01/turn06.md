```python
from itertools import product, combinations
from collections import Counter
import numpy as np
from pysat.solvers import Glucose3

# Test all length-four words of the 48 explicitly defined sectors, not
# just the 23 dominance-minimal sectors. Rotation acts on whole sectors.
def disk(shapes):
    fs = []
    n = 9  # hub 0, inner/outer rung i = (1+2i,2+2i)
    for i,s in enumerate(shapes):
        j = (i+1)%4
        a,b,A,B = 1+2*i,2+2*i,1+2*j,2+2*j
        fs.append((0,a,A))
        if s == 0:
            fs.extend([(a,b,B),(a,B,A)])
        elif s == 1:
            fs.extend([(a,b,A),(b,B,A)])
        else:
            quad = (a,b,B,A)
            fs.extend((quad[k],quad[(k+1)%4],n) for k in range(4))
            n += 1
    return n,fs

def adjacency(n,fs):
    adj = [set() for _ in range(n)]
    arcs = Counter()
    for f in fs:
        assert len(set(f)) == 3
        for u,v in zip(f,f[1:]+f[:1]):
            adj[u].add(v)
            adj[v].add(u)
            arcs[u,v] += 1
    assert max(arcs.values()) == 1
    assert {(u,v) for u,v in arcs if (v,u) not in arcs} == {(2,4),(4,6),(6,8),(8,2)}
    assert n - sum(map(len,adj))//2 + len(fs) == 1
    return adj

def solve_graph(n,fs,M):
    expanded = []
    nv = n
    for i,f in enumerate(fs):
        if M >> i & 1:
            expanded.extend((f[k],f[(k+1)%3],nv) for k in range(3))
            nv += 1
        else:
            expanded.append(f)
    adj = adjacency(nv,expanded)
    def x(v,c): return 4*v+c+1
    C = range(4)
    cnf = []
    for v,nb in enumerate(adj):
        cnf.append([x(v,c) for c in C])
        cnf.extend([-x(v,c),-x(v,d)] for c,d in combinations(C,2))
        t = min(len(nb),3)
        if t:
            for S in combinations(C,t-1):
                cnf.append([x(u,c) for u in sorted(nb) for c in C if c not in S])
    with Glucose3(bootstrap_with=cnf,with_proof=True) as solver:
        if not solver.solve():
            print("UNSAT shapes",shapes,"face mask",M,"bounded faces",expanded,
                  "outer face",(8,6,4,2),"CNF",cnf,"DRUP",solver.get_proof(),flush=True)
            raise SystemExit
        model = set(solver.get_model())
    phi = tuple(next(c for c in C if x(v,c) in model) for v in range(nv))
    counts = tuple(len({phi[u] for u in nb}) for nb in adj)
    assert all(k >= min(3,len(nb)) for k,nb in zip(counts,adj))
    return phi,counts

shape_count = marked_count = labeled = solves = largest = 0
hub_hist = Counter()
for shapes in product(range(3),repeat=4):
    rots = {shapes[i:]+shapes[:i] for i in range(4)}
    if shapes != min(rots):
        continue
    n,fs = disk(shapes)
    core = adjacency(n,fs)
    assert min(map(len,core)) >= 3
    F = len(fs)
    remaining = np.arange(1 << F,dtype=np.uint32)
    local_solves = 0
    while remaining.size:
        # Solve the final graph for an uncovered marking, without any port
        # constraints. Transfer only this particular core witness.
        M = int(remaining[-1])
        phi,_ = solve_graph(n,fs,M)
        c = phi[:n]
        base = [sum(1 << k for k in {c[u] for u in nb}) for nb in core]
        added = [[0]*4 for _ in core]
        incident = [0]*n
        rainbow = 0
        for i,f in enumerate(fs):
            cs = {c[v] for v in f}
            if len(cs) == 3:
                rainbow |= 1 << i
                missing = next(iter(set(range(4))-cs))
                for v in f:
                    added[v][missing] |= 1 << i
                    incident[v] |= 1 << i
        ok = (remaining & (((1 << F)-1) ^ rainbow)) == 0
        for v,z in enumerate(base):
            if z.bit_count() < 3:
                ok &= (remaining & incident[v]) != 0
        assert ok[-1]
        chosen = remaining[ok]

        # Independently recount the open-neighborhood colors for every
        # transferred marking. Guards take the missing color of their face.
        for v,z in enumerate(base):
            counts = np.full(chosen.size,z.bit_count(),dtype=np.uint8)
            for k,faces_with_missing_k in enumerate(added[v]):
                if not (z >> k & 1) and faces_with_missing_k:
                    counts += (chosen & faces_with_missing_k) != 0
            assert np.all(counts >= 3)
            if v == 0:
                for k in (3,4):
                    hub_hist[k] += len(rots)*int(np.count_nonzero(counts == k))
        for i,f in enumerate(fs):
            if np.any(chosen & (1 << i)):
                assert len({c[v] for v in f}) == 3  # every such guard sees exactly three
        remaining = remaining[~ok]
        local_solves += 1
    shape_count += 1
    solves += local_solves
    largest = max(largest,local_solves)
    marked_count += 1 << F
    labeled += len(rots) << F

assert labeled == 48**4 == sum(hub_hist.values())
print("shape necklaces",shape_count,"markings recounted before shape rotations",marked_count,
      "labeled SAT words",labeled,"sector rotation classes",(48**4+48**2+2*48)//4)
print("SAT core witnesses",solves,"largest number for one shape word",largest,
      "hub counts in transferred witnesses",dict(sorted(hub_hist.items())))

shapes = (0,1,2,2)
masks = (2,3,8,17)
M = shift = 0
for s,m in zip(shapes,masks):
    M |= m << shift
    shift += 5 if s == 2 else 3
n,fs = disk(shapes)
phi,counts = solve_graph(n,fs,M)
print("independently marked example",list(zip(shapes,masks)),
      "colors",phi,"open-neighborhood counts",counts)
```
