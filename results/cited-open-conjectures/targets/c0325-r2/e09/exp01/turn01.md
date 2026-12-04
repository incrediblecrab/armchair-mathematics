```python
from itertools import combinations, permutations, product
from collections import Counter
from functools import lru_cache
from threading import Timer
import gzip, json, tempfile
import numpy as np
from sympy import nextprime, sqrt_mod
from pysat.solvers import Solver

# Coordinates are a+b*phi, phi^2=phi+1. All roots have squared length 4.
Z, I, T, U = (0,0), (1,0), (0,1), (-1,1)
def neg(v):
    return tuple((-a,-b) for a,b in v)
def canonical(v):
    return max(v,neg(v))
roots = set()
for i in range(4):
    roots.add(canonical(tuple((2,0) if j==i else Z for j in range(4))))
for signs in product((-1,1),repeat=4):
    roots.add(canonical(tuple((s,0) for s in signs)))
for perm in permutations(range(4)):
    if sum(perm[i]>perm[j] for i,j in combinations(range(4),2))%2:
        continue
    for signs in product((-1,1),repeat=3):
        v = (Z,) + tuple((s*a,s*b) for s,(a,b) in zip(signs,(I,T,U)))
        roots.add(canonical(tuple(v[i] for i in perm)))
sroot = ((2,0),Z,Z,Z)
roots = [sroot]+sorted(roots-{sroot})
assert len(roots)==60

# In both real embeddings every entry has absolute value <=2. The norm
# of a nonzero minor of order <=4 has absolute value <=(4!*2^4)^2.
# Reduction at a split prime exceeding that bound detects zeros exactly.
p = int(nextprime(384**2))
while p%5 not in (1,4):
    p = int(nextprime(p))
phi = (1+int(sqrt_mod(5,p)))*pow(2,-1,p)%p
V = np.array([[(a+b*phi)%p for a,b in r] for r in roots],dtype=np.int64)
def proj(v):
    v = np.asarray(v,dtype=np.int64)%p
    return tuple(map(int,v*pow(int(v[np.flatnonzero(v)[0]]),-1,p)%p))
def minor(a,b):
    return (V[:,a,None]*V[None,:,b]-V[:,b,None]*V[None,:,a])%p
K = {}
for d in range(4):
    a,b,c = [i for i in range(4) if i!=d]
    K[d] = ((-1)**d*(minor(a,b)[:,:,None]*V[:,c]
                     -minor(a,c)[:,:,None]*V[:,b]
                     +minor(b,c)[:,:,None]*V[:,a]))%p
K = np.stack([K[i] for i in range(4)],axis=-1)
line_member = ~K.any(axis=3)
L = sorted({tuple(map(int,np.flatnonzero(line_member[i,j])))
            for i,j in combinations(range(60),2)})
plane_normals = {proj(K[i,j,k]) for i,j,k in combinations(range(60),3)
                 if K[i,j,k].any()}
P = sorted(tuple(map(int,np.flatnonzero(np.array(u)@V.T%p==0)))
           for u in plane_normals)
assert (len(L),len(P),len(set(P)))==(722,1320,1320)
pencil = [F for F in L if 0 in F]
print("prime, phi:",p,phi,"flat sizes:",
      dict(sorted(Counter(map(len,L)).items())),
      dict(sorted(Counter(map(len,P)).items())),flush=True)

index = {proj(v):i for i,v in enumerate(V)}
refl,stab = [],[]
for i,r in enumerate(V):
    coeff = ((V@r%p)*pow(2,-1,p))%p
    g = tuple(index[proj(v)] for v in (V-coeff[:,None]*r)%p)
    assert len(set(g))==60
    refl.append(g)
    if g[0]==0:
        stab.append(g)
def orbit(seed,gens,act):
    seen,todo = {seed},[seed]
    while todo:
        a = todo.pop()
        for g in gens:
            b = act(a,g)
            if b not in seen:
                seen.add(b)
                todo.append(b)
    return seen
assert len(orbit(0,refl,lambda i,g:g[i]))==60
pairs = {ab for F in pencil for ab in combinations(F[1:],2)}
orbits = []
while pairs:
    seed = min(pairs)
    o = orbit(seed,stab,lambda ab,g:tuple(sorted((g[ab[0]],g[ab[1]]))))
    assert o<=pairs
    orbits.append((seed,len(o)))
    pairs -= o
print("singleton collision pair orbits:",orbits,flush=True)

def build(k,local):
    # Color 0 of the mathematical partition is the fixed singleton {root 0}.
    # x[i,c] uses c=0,...,k-1 for the OTHER colors; no color means omitted.
    cnf = []
    add = cnf.append
    n = 0
    def new():
        nonlocal n
        n += 1
        return n
    x = {(i,c):new() for i in range(1,60) for c in range(k)}
    cs = range(k)
    for i in range(1,60):
        for c,d in combinations(cs,2):
            add([-x[i,c],-x[i,d]])
    for c in cs:
        add([x[i,c] for i in range(1,60)])
    def occ(xs):
        if len(xs)==1:
            return xs[0]
        u = new()
        add([-u]+xs)
        for a in xs:
            add([-a,u])
        return u
    def singles(F):
        # If any color is present, one witness must name a color of count 1.
        w = [new() for c in cs]
        for c in cs:
            xs = [x[i,c] for i in F]
            add([-w[c]]+xs)
            for a,b in combinations(xs,2):
                add([-w[c],-a,-b])
            for a in xs:
                add([-a]+w)
    traces = [[] for c in cs]
    for F in L:
        if 0 in F:
            F = F[1:]
            u = [occ([x[i,c] for i in F]) for c in cs]
            for a,b in combinations(u,2):
                add([-a,-b])
            if local:
                # The pivot is the singleton. Every nonempty trace is covered;
                # impose injectivity on its exact ambient rank-two flat.
                for c in cs:
                    traces[c].append(u[c])
                    for i,j in combinations(F,2):
                        add([-x[i,c],-x[j,c]])
        elif len(F)==2:
            i,j = F
            for c in cs:
                add([-x[i,c],-x[j,c]])
        else:
            singles(F)
            if k==3:
                add([-occ([x[i,c] for i in F]) for c in cs])
    for F in P:
        if 0 not in F:
            singles(F)
        elif k==3:
            # A dependent four-color transversal is contained in an ambient
            # rank-three flat through 0. For k=2 the pencil test suffices.
            add([-occ([x[i,c] for i in F if i]) for c in cs])
    if local:
        # Exact local defect test, not the implication "collision-free => nice".
        # A failed deletion flat must lose its only singleton, the pivot.
        # A failed restriction flat lifts to a flat through the pivot; if no
        # outside color is singleton there, original niceness again forces
        # the pivot to be alone in its color there. Localize to this flat.
        # The resulting nice subarrangement has {0} as a block, 1..3 other
        # colors, and retains bijectivity. Its TOP is the offending flat.
        # Conversely every such local witness is tested at its actual top.
        # A dependent restriction transversal would lift, together with the
        # pivot, to a dependent original transversal (same flat rank test).
        gate = new()
        for c in cs:
            # Positive colors are nonempty. Test count != 1 separately on
            # deleted normals and on DISTINCT nonempty traces of this color.
            for cond,vs in [(gate,[x[i,c] for i in range(1,60)]),
                            (-gate,traces[c])]:
                for j in range(len(vs)):
                    add([-cond]+vs[:j]+vs[j+1:])
        cases = [("deletion OR restriction top defect",[])]
    else:
        # Every trace is hit: a missing outside representative would give
        # a nonempty line of >=2 elements entirely in the pivot's block.
        # Therefore a nonbijective pivot has two outside points on one line.
        # They must have the same color by transversal independence.
        @lru_cache(None)
        def pair(i,j,c):
            y = new()
            add([-y,x[i,c]])
            add([-y,x[j,c]])
            return y
        for h in range(1,60):
            ab = [ij for F in L if h in F for ij in
                  combinations([i for i in F if i not in (0,h)],2)]
            for c in cs:
                add([-x[h,c]]+[pair(i,j,d) for i,j in ab for d in cs if d!=c])
        cases = [(str((i,j)),[x[i,0],x[j,0]]) for (i,j),_ in orbits]
    return cnf,x,cases

def run(k,local):
    cnf,x,cases = build(k,local)
    tag = ("localized bijective-pivot defect" if local else "all pivots nonbijective")
    with Solver(name='g4',bootstrap_with=cnf) as solver:
        print(tag,k,"vars/clauses",solver.nof_vars(),len(cnf),flush=True)
        for case,assumptions in cases:
            timer = Timer(25,solver.interrupt)
            timer.start()
            try:
                ans = solver.solve_limited(assumptions=assumptions,expect_interrupt=True)
            finally:
                timer.cancel()
                timer.join()
                solver.clear_interrupt()
            print(tag,k,case,{True:"SAT",False:"UNSAT",None:"UNKNOWN"}[ans],flush=True)
            if ans is True:
                model = set(solver.get_model())
                blocks = [[0]]+[[i for i in range(1,60) if x[i,c] in model]
                                for c in range(k)]
                print("blocks",blocks,"normals",[[roots[i] for i in B] for B in blocks],flush=True)
            if ans is None:
                with tempfile.NamedTemporaryFile(prefix="h4-pivot-",suffix=".json.gz",
                                                 delete=False) as f:
                    with gzip.GzipFile(fileobj=f,mode="wb") as z:
                        z.write(json.dumps([cnf,assumptions,roots,k,local]).encode())
                    print("retry file",f.name,flush=True)
for k in (1,2,3):
    run(k,True)
run(3,False)
```
