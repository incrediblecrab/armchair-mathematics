```python
from itertools import combinations, permutations, product
from hashlib import sha256
from pysat.solvers import Glucose4, Minisat22

def check_triangle(sizes):
    a,b,c = sizes
    n = sum(sizes)
    C = [tuple(range(a)),tuple(range(a,a+b)),tuple(range(a+b,n))]
    cnf = []
    add = cnf.append
    def color(v,k): return 1+5*v+k
    top = 5*n
    for v in range(n):
        row = [color(v,k) for k in range(5)]
        add(row)
        for i,j in combinations(row,2): add([-i,-j])
        for k in range(1,5):
            add([-color(v,k)] + [color(u,k-1) for u in range(v)])
    for k in range(5):
        for S in combinations(range(n),4): add([-color(v,k) for v in S])
        for V in C:
            for i,v in enumerate(V): add([-color(v,k),-color(V[i-1],k)])
    arc, hole = {}, {}
    for p in range(3):
        U,V = C[p],C[(p+1)%3]
        for u,v in product(U,V):
            pos,neg,h = top+1,top+2,top+3
            top += 3
            arc[u,v],arc[v,u],hole[u,v] = pos,neg,h
            add([pos,neg,h])
            for i,j in combinations((pos,neg,h),2): add([-i,-j])
            for k in range(5):
                add([-color(u,k),-color(v,k),h])
                add([-h,-color(u,k),color(v,k)])
        # In a forward-ordered pair, a backward cell must have a hole
        # immediately before it under (i,j) -> (i+1,j-1).
        for i,u in enumerate(U):
            for j,v in enumerate(V):
                add([-arc[v,u],hole[U[i-1],V[(j+1)%len(V)]]])

    # Cut 3 or 4 backbone arcs, hitting all three cycles. A matching
    # to the resulting path starts using only inter-cycle jumps leaves
    # at most floor(number of paths / 2) <= 2 cycles.
    owner = {v:p for p,V in enumerate(C) for v in V}
    succ = {v:V[(i+1)%len(V)] for V in C for i,v in enumerate(V)}
    for K in (3,4):
        for tails in combinations(range(n),K):
            if len({owner[v] for v in tails})!=3: continue
            starts = tuple(succ[v] for v in tails)
            for dst in permutations(starts):
                if all(owner[u]!=owner[v] for u,v in zip(tails,dst)):
                    add([-arc[u,v] for u,v in zip(tails,dst)])

    with Glucose4(bootstrap_with=cnf,with_proof=True) as s:
        s.conf_budget(30000)
        ans = s.solve_limited()
        stats = s.accum_stats()["conflicts"]
        if ans is not False:
            print("triangle",sizes,"result",ans,"conflicts",stats,flush=True)
            return
        proof = s.get_proof()
    # Ignore deletion hints; verify each addition by unit propagation
    # against only the original clauses and previously verified additions.
    steps = 0
    with Minisat22(bootstrap_with=cnf) as r:
        for line in proof:
            if line.startswith("d"): continue
            row = list(map(int,line.split()))
            assert row[-1]==0
            cl = row[:-1]
            assert not r.propagate(assumptions=[-l for l in cl])[0], (sizes,line)
            r.add_clause(cl)
            steps += 1
        assert not r.propagate()[0], sizes
    print("triangle",sizes,"RUP verified",steps,"conflicts",stats,
          "sha256",sha256("\n".join(proof).encode()).hexdigest(),flush=True)

for a in range(3,6):
    for b in range(a,7):
        for c in range(b,10):
            if a+b+c in (9,10,11,12,15):
                check_triangle((a,b,c))
```
