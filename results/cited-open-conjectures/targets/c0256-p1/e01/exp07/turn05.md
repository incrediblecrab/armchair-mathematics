```python
from itertools import combinations, combinations_with_replacement
from math import gcd
from multiprocessing import get_context
from time import monotonic
from pysat.card import CardEnc, EncType, ITotalizer
from pysat.formula import IDPool
from pysat.solvers import Solver

# At N=256 the remaining minimal-counterexample splits have 81..83 odds.
# Search all 24 boxes, allowing arbitrary numbers of partially filled labels.
N = 256
M = N // 2

def cube(x, y, z):
    return tuple(sorted({x, y, z, (x+y)%N, (x+z)%N, (y+z)%N, (x+y+z)%N}))

# Eagerly forbid all even cubes and two useful types of mixed cubes.
# Other cube clauses will be separated exactly on each SAT model.
even_edges = {cube(x,y,z) for x,y,z in
              combinations_with_replacement(range(2,N,2), 3)}
mixed_edges = {cube(x,y,z) for x in range(1,N) for z in range(1,N)
               for y in (x,3*x%N) if (x|y|z)&1}
edges = sorted((e for e in even_edges | mixed_edges if 0 not in e),
               key=lambda e:(len(e),e))
del even_edges, mixed_edges
# Remove edges already covered by a very short clause.
short = set()
kept = []
for e in edges:
    if any(t in short for n in range(2,min(len(e),5))
           for t in combinations(e,n)):
        continue
    kept.append(tuple(-x-1 for x in e))
    if len(e) <= 4:
        short.add(e)
del edges, short
print("initial distinct cube clauses after pruning:",len(kept),flush=True)

def experiment(B,H):
    assert 8*B*H == N
    pool = IDPool(start_from=N+1)
    var = pool.id
    solver = Solver(name='cadical195', bootstrap_with=kept)
    add = solver.add_clause
    def card(xs, b, lower=False, gate=None):
        fn = CardEnc.atleast if lower else CardEnc.atmost
        for c in fn(lits=xs,bound=b,vpool=pool,
                    encoding=EncType.cardnetwrk).clauses:
            add(c if gate is None else [-gate,*c])

    add([-1])  # zero itself is a cube
    odds = list(range(2,N+1,2))
    evens = list(range(1,N+1,2))
    mid = [x+1 for x in range(2,N,4)]
    deep = [x+1 for x in range(0,N,4)]
    # Select a claimed lower bound s for the odd area and the complementary
    # lower bound for the even area. No assumption that boxes are shrinkable.
    choose = [var() for _ in range(3)]
    add(choose)
    card(odds,81,True)
    card(odds,83)
    card(evens,78,True)
    card(mid,47)
    card(deep,33,True)
    for s,sel in zip(range(81,84),choose):
        if s>81:
            card(odds,s,True,sel)
            card(mid,M-s,False,sel)
        if s<83:
            card(evens,161-s,True,sel)
    # Safe subgroup bounds: Meng's 2/3 and the (o,o,o) incidence inequality.
    for scale in (2,4,8,16,32):
        size = N//scale
        card([scale*i+1 for i in range(size)],2*size//3)
        card([scale*i+1 for i in range(size) if i%4],size//2)

    # A selected pair 2a,4a forces every +a orbit in the odd indices
    # to avoid 111. Include the orbit capacity as a redundant SAT cut.
    for g in (1,2,4,8,16,32,64):
        L = M//g
        cap = 2*L//3
        gate = var()
        for a in range(1,M):
            if gcd(a,M)==g:
                add([-(2*a+1),-((4*a)%N+1),gate])
        if g*cap<81:
            add([-gate])
        elif g>1:
            for i in range(g):
                xs = [2*j+2 for j in range(i,M,g)]
                card(xs,cap,False,gate)
                card(xs,81-(g-1)*cap,True,gate)

    no_shear = var()
    partial_even = []
    for r in range(8):
        for j in range(3):
            us = list(range(j,B,3))
            lo = [var() for _ in us]
            hi = [var() for _ in range(H)]
            # A consecutive low block; a cyclic high interval has <=1 rise.
            for a,b,c in combinations(range(len(us)),3):
                add([-lo[a],lo[b],-lo[c]])
            rise = [var() for _ in hi]
            for v in range(H):
                add([-hi[v],hi[v-1],rise[v]])
            for a,b in combinations(rise,2):
                add([-a,-b])
            slopes = [var() for _ in range(H if len(us)>1 else 1)]
            add(slopes)
            add([-no_shear,slopes[0]])
            for a,b in combinations(slopes,2):
                add([-a,-b])
            cells = []
            for t,u in enumerate(us):
                for v in range(H):
                    p = (r+8*(u+3*B*v))%N+1
                    cells.append(p)
                    add([-p,lo[t]])
                    for h,sel in enumerate(slopes):
                        b = hi[(v-h*t)%H]
                        add([-sel,-p,b])
                        add([-sel,-lo[t],-b,p])
            if r%2==0:
                flag = var()
                partial_even.append(flag)
                for p in cells[1:]:
                    add([flag,-p,cells[0]])
                    add([flag,p,-cells[0]])
    with ITotalizer(lits=partial_even, ubound=4,top_id=pool.top) as tot:
        solver.append_formula(tot.cnf.clauses)
        caps = {k:-tot.rhs[k] for k in (2,4)}

    for desc,assum in (("sheared <=2 partial even labels",[caps[2]]),
                       ("sheared <=4 partial even labels",[caps[4]]),
                       ("all unsheared",[no_shear]),("all sheared",[])):
        models = cuts = 0
        print("starting",B,H,desc,flush=True)
        while solver.solve(assumptions=assum):
            A = {v-1 for v in solver.get_model() if 1<=v<=N}
            assert len(A)>=161 and 81<=sum(x%2 for x in A)<=83
            mask = sum(1<<x for x in A)
            dbl = mask | (mask<<N)
            count = 0
            violated = set()
            for x in A:
                for y in A:
                    xy = (x+y)%N
                    if xy not in A:
                        continue
                    zs = mask & (dbl>>x) & (dbl>>y) & (dbl>>xy)
                    count += zs.bit_count()
                    if x<=y and zs:
                        z = (zs & -zs).bit_length()-1
                        violated.add(cube(x,y,z))
            models += 1
            if count==0:
                assert not any(set(cube(x,y,z))<=A for x,y,z in
                               combinations_with_replacement(sorted(A),3))
                print("COUNTEREXAMPLE",B,H,desc,len(A),"ordered cubes",count,
                      "residues",sorted(A),flush=True)
                return
            assert violated
            for edge in sorted(violated,key=lambda e:(len(e),e))[:512]:
                add([-x-1 for x in edge])
                cuts += 1
        print("UNSAT",B,H,desc,"separated models/clauses",models,cuts,flush=True)
    solver.delete()

ctx = get_context("fork")
for B,H in ((16,2),(8,4),(4,8)):
    p = ctx.Process(target=experiment,args=(B,H))
    p.start()
    p.join(83)
    if p.is_alive():
        p.terminate()
        p.join()
        print("time limit for layout",B,H,"unfinished phase is UNKNOWN",flush=True)
    elif p.exitcode:
        print("worker failed",B,H,p.exitcode,flush=True)
```
