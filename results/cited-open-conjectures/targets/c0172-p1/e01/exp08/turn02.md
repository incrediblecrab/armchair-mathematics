```python
from itertools import combinations
from collections import Counter
from pysat.solvers import Solver

T = list(combinations(range(4), 3))
B = [(p, 2+i, 2+(i+1)%5) for p in (0,1) for i in range(5)]
C = range(4)

# Test a composable lower bound on the punctured-edge interface table.
# With distinct end colors and any prescribed t, both ends must either
# already see three colors in the patch or see t on a strictly interior neighbor.
def sweep(name, faces, deleted, rooted):
    F = [tuple(x for x in f if x != deleted) for f in faces]
    V = sorted(set().union(*F))
    base = {v:set() for v in V}
    for f in F:
        for x,y in combinations(f,2):
            base[x].add(y)
            base[y].add(x)
    port = () if rooted else F[0]
    slots = F if rooted else F[1:]
    assert rooted or len(port)==2
    hist = Counter()
    failures = []
    def var(v,t): return 1+4*v+t
    for s in range(1<<len(slots)):
        nb = {v:set(n) for v,n in base.items()}
        covered = set()
        vertices = list(V)
        diseq = set()
        for i,f in enumerate(slots):
            if not (s>>i)&1: continue
            diseq.update(tuple(sorted(e)) for e in combinations(f,2))
            if len(f)==3:
                # The verified intact invariant gives all corners three colors.
                covered.update(f)
            else:
                # This stands for a single chosen common request to this child.
                q = 10+i
                vertices.append(q)
                for v in f: nb[v].add(q)
        cnf = []
        for v in vertices:
            cnf.append([var(v,t) for t in C])
            cnf.extend([ -var(v,a), -var(v,b)] for a,b in combinations(C,2))
        for x,y in diseq:
            cnf.extend([-var(x,t),-var(y,t)] for t in C)
        for v in V:
            if v in covered: continue
            if v not in port:
                k = min(3,len(nb[v]))
                for P in combinations(C,k-1):
                    cnf.append([var(w,t) for w in nb[v] for t in C if t not in P])
            else:
                inside = nb[v]-set(port)
                for P in combinations(C,2):
                    outside = [var(w,t) for w in nb[v] for t in C if t not in P]
                    for req in C:
                        cnf.append([-200-req] + outside + [var(w,req) for w in inside])
        if port:
            cnf.extend([[var(port[0],0)],[var(port[1],1)]])
        key = 0
        with Solver(name='g3', bootstrap_with=cnf) as solver:
            for req in ([0] if rooted else C):
                if not solver.solve(assumptions=[] if rooted else [200+req]): continue
                key |= 1<<req
                pos = set(solver.get_model())
                c = {v:next(t for t in C if var(v,t) in pos) for v in vertices}
                assert all(c[x]!=c[y] for x,y in diseq)
                for v in set(V)-covered:
                    seen = {c[w] for w in nb[v]}
                    if v in port:
                        assert len(seen)>=3 or req in {c[w] for w in nb[v]-set(port)}
                    else:
                        assert len(seen)>=min(3,len(nb[v]))
        hist[key]+=1
        if key != (1 if rooted else 15):
            failures.append((s,key))
    print(name, "root" if rooted else "edge-port", "request-bitmask histogram", dict(sorted(hist.items())),
          "first failing (occupancy, supported requests)", failures[:20], flush=True)

for name,faces,deleted in [('T',T,0),('B-pole',B,0),('B-rim-left',B,2)]:
    sweep(name,faces,deleted,False)
    sweep(name,faces,deleted,True)
```
