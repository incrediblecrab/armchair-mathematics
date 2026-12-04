```python
from itertools import combinations, combinations_with_replacement
from multiprocessing import get_context
from time import monotonic
from pysat.solvers import Solver

# Project each remaining four-path profile to its two longest paths.
# Deleting either path's last vertex preserves its order and all avoidances.
profiles = [p for p in combinations_with_replacement(range(1,11),4) if sum(p)==28]
targets = sorted({(p[3],p[2]) for p in profiles})
print("required two-path projections:", targets, flush=True)

def test(pair, conn):
    p,q = pair
    n = p+q
    V = range(n)
    E = {ij:k for k,ij in enumerate(combinations(V,2),1)}
    top = len(E)
    with Solver(name="g4") as s:
        add = s.add_clause
        def var():
            nonlocal top
            top += 1
            return top
        def exactly_one(xs):
            add(xs)
            for x,y in combinations(xs,2):
                add([-x,-y])

        # Each path rank occupies one position, and each position one rank.
        # Rank r (zero-based) can occur anywhere from r to r+n-m.
        occupants = [[] for _ in V]
        grids = []
        for m in (p,q):
            grid = [{i:var() for i in range(r,r+n-m+1)} for r in range(m)]
            grids.append(grid)
            for r,row in enumerate(grid):
                exactly_one(list(row.values()))
                for i,x in row.items():
                    occupants[i].append(x)
                    if r:
                        for j,y in grid[r-1].items():
                            add([-x,-y] if j>=i else [-x,-y,E[j,i]])
                    if r>=5:
                        for j,y in grid[r-5].items():
                            if j<i:
                                add([-x,-y,-E[j,i]])
        for xs in occupants:
            exactly_one(xs)
        if p==q:
            add([grids[0][0][0]])

        # Full avoidance, with redundant factored implications for propagation.
        for a,b,c,d,h,f in combinations(V,6):
            add([-E[a,b],-E[b,c],-E[c,d],-E[d,h],-E[h,f],-E[a,f]])
            add([E[a,f],E[b,f],E[b,h],E[c,h],E[c,d]])
        P2 = {ij:var() for ij in E}
        P3 = {ij:var() for ij in E}
        Bcol = {ij:var() for ij in E}
        Brow = {ij:var() for ij in E}
        outer = {ij:var() for ij in E}
        inner = {ij:var() for ij in E}
        for a,b,c in combinations(V,3):
            add([-E[a,b],-E[b,c],P2[a,c]])
            add([-P2[a,b],-E[b,c],P3[a,c]])
            add([-P2[a,b],-P3[b,c],-E[a,c]])
            add([E[a,c],E[b,c],Bcol[b,c]])
            add([E[a,b],E[a,c],Brow[a,c]])
            add([-Bcol[a,c],outer[a,b]])
            add([-Brow[b,c],inner[a,c]])
        for ij in E:
            add([-outer[ij], E[ij], -inner[ij]])

        if not s.solve():
            conn.send(("UNSAT",))
        else:
            model = set(s.get_model())
            red = {ij for ij,x in E.items() if x in model}
            chains = [[next(i for i,x in row.items() if x in model) for row in g]
                      for g in grids]
            assert sorted(i for chain in chains for i in chain)==list(V)
            assert all((i,j) in red for chain in chains for i,j in zip(chain,chain[1:]))
            nr = nb = 0
            for a,b,c,d,h,f in combinations(V,6):
                nr += all(x in red for x in ((a,b),(b,c),(c,d),(d,h),(h,f),(a,f)))
                nb += all(x not in red for x in ((a,f),(b,f),(b,h),(c,h),(c,d)))
            assert nr==nb==0
            rows = tuple(format(sum(1<<(j-i-1) for j in range(i+1,n)
                                    if (i,j) in red),"x") for i in range(n-1))
            conn.send(("SAT", chains, rows, nr, nb))
    conn.close()

ctx = get_context("fork")
sat, unsat, unknown = [], [], []
deadline = monotonic()+265
while True:
    todo = [(p,q) for p,q in targets if (p,q) not in unknown
            and not any(p<=a and q<=b for a,b in sat)
            and not any(p>=a and q>=b for a,b in unsat)]
    if not todo or monotonic()>deadline-2:
        break
    def score(t):
        a,b=t
        up=sum(p>=a and q>=b for p,q in todo)
        down=sum(p<=a and q<=b for p,q in todo)
        return (min(up,down), up+down, -sum(t))
    t=max(todo,key=score)
    rd,wr=ctx.Pipe(False)
    proc=ctx.Process(target=test,args=(t,wr))
    proc.start()
    wr.close()
    wait=min(24,deadline-monotonic())
    result=rd.recv() if rd.poll(max(0,wait)) else ("UNKNOWN",)
    if proc.is_alive():
        proc.terminate()
    proc.join()
    rd.close()
    {"SAT":sat,"UNSAT":unsat,"UNKNOWN":unknown}[result[0]].append(t)
    print(t,result,flush=True)

remaining=[p for p in profiles if not any(p[3]>=a and p[2]>=b for a,b in unsat)]
print("four-path profiles excluded by two-path projection:",len(profiles)-len(remaining),
      "of",len(profiles),"; remaining:",remaining,flush=True)
```
