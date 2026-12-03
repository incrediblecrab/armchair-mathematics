```python
from itertools import combinations
from collections import Counter
from pysat.solvers import Solver

C = range(4)
T = list(combinations(range(4), 3))
B = [(p, 2+i, 2+(i+1)%5) for p in (0,1) for i in range(5)]

# Weaken the edge-port invariant only by restricting the common request
# to one of the two colors ABSENT from the ends. Apply that restriction
# on every child request as well, so success would close the induction.
def check(name, faces, deleted, rooted):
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
    def lit(v,t): return 1+4*v+t
    for s in range(1<<len(slots)):
        nb = {v:set(n) for v,n in base.items()}
        covered, diseq = set(), set()
        vertices = list(V)
        for i,f in enumerate(slots):
            if not (s>>i)&1: continue
            diseq.update(tuple(sorted(e)) for e in combinations(f,2))
            if len(f)==3:
                covered.update(f)
            else:
                q = 10+i
                vertices.append(q)
                for v in f:
                    nb[v].add(q)
                    diseq.add((v,q))
        cnf = []
        for v in vertices:
            cnf.append([lit(v,t) for t in C])
            cnf.extend([-lit(v,a),-lit(v,b)] for a,b in combinations(C,2))
        for x,y in diseq:
            cnf.extend([-lit(x,t),-lit(y,t)] for t in C)
        # Normalize the ordered ends to 0,1 and the absent request to 2.
        if port:
            cnf.extend([[lit(port[0],0)],[lit(port[1],1)]])
        for v in set(V)-covered:
            if v in port:
                for P in combinations(C,2):
                    cnf.append([lit(w,t) for w in nb[v] for t in C if t not in P]
                               + [lit(w,2) for w in nb[v]-set(port)])
            else:
                # The cap is exact: either no child touches v, or a child
                # covers it, or a virtual neighbor raises degree to >=3.
                k = min(3,len(nb[v]))
                for P in combinations(C,k-1):
                    cnf.append([lit(w,t) for w in nb[v] for t in C if t not in P])
        with Solver(name='g3', bootstrap_with=cnf) as solver:
            found = solver.solve()
            hist[found] += 1
            if not found:
                failures.append(s)
                continue
            pos = set(solver.get_model())
            c = {v:next(t for t in C if lit(v,t) in pos) for v in vertices}
            assert all(c[x]!=c[y] for x,y in diseq)
            for v in set(V)-covered:
                seen = {c[w] for w in nb[v]}
                if v in port:
                    assert len(seen)>=3 or any(c[w]==2 for w in nb[v]-set(port))
                else:
                    assert len(seen)>=min(3,len(nb[v]))
    print(name, "root" if rooted else "edge-port", "transition counts", dict(hist),
          "first failing occupancy masks", failures[:32], flush=True)

for name,faces,deleted in [('T',T,0),('B-pole',B,0),('B-rim',B,2)]:
    check(name,faces,deleted,False)
    check(name,faces,deleted,True)
```
