```python
from itertools import combinations
from pysat.solvers import Solver

# Seek a common growth gauge G(x,y)^5=x^3*y^2 for arbitrary words
# in the two pinned families, not just individual or alternating squares.
# A qualitative obstruction is enough; impose it only on a Hamming ball.
def local(n, groups, radius, use_edge):
    E = [sum(1 << i for i in e) for g in groups for e in combinations(g, 2)]
    layers = [[sum(1 << i for i in e) for e in combinations(range(n), k)]
              for k in range(radius+1)]
    db = [[-1]] + [[-((1 << i)+1)] for i in range(n)] + [[e+1] for e in E]
    for k,layer in enumerate(layers):
        for x in layer:
            up = [(x ^ (1 << i))+1 for i in range(n) if not x >> i & 1 and k < radius]
            dn = [(x ^ (1 << i))+1 for i in range(n) if x >> i & 1]
            # False rows: up<=2, down<=1, and no mixed crossing.
            for S in combinations(up,3): db.append([x+1, *(-v for v in S)])
            for S in combinations(dn,2): db.append([x+1, *(-v for v in S)])
            for i in up:
                for j in dn: db.append([x+1,-i,-j])
            # True rows: down<=3. At a pinned edge, both downs cross;
            # optionally assume at most three additional up-crossings.
            for S in combinations(dn,4): db.append([-(x+1), *S])
            if use_edge and x in E:
                for S in combinations(up,4): db.append(list(S))
    with Solver(name='g3', bootstrap_with=db, with_proof=True) as s:
        sat = s.solve()
        if sat:
            print(n, radius, use_edge, "SAT",len(db),flush=True)
            return True
        proof = s.get_proof()
    # RUP-check additions with a fresh propagation-only checker.
    with Solver(name='g3', bootstrap_with=db) as ck:
        for line in proof:
            if line.startswith("d "): continue
            c = list(map(int,line.split()))
            assert c.pop() == 0
            ok,_ = ck.propagate(assumptions=[-v for v in c])
            if ok:
                # A root contradiction can be recorded by the solver before
                # propagate() starts. Verify it by elementary unit closure.
                def root_conflict():
                    units=set()
                    while True:
                        before=len(units)
                        for clause in db:
                            if any(v in units for v in clause): continue
                            rem=[v for v in clause if -v not in units]
                            if not rem: return True
                            if len(rem)==1: units.add(rem[0])
                        if len(units)==before: return False
                assert root_conflict()
                break
            db.append(c)
            ck.add_clause(c)
        else:
            assert [] in db
    print(n,radius,use_edge,"UNSAT, RUP checked",len(proof),"proof lines",flush=True)
    return False

gs = [range(3)] + [[i,i+1] for i in (3,5,7,9,11)]
for rad in (3,4,5,6):
    if not local(13,gs,rad,False): break
    if not local(13,gs,rad,True): break
```
