```python
from itertools import combinations_with_replacement as triples, permutations
from threading import Timer
import numpy as np
from pysat.solvers import Minicard

# Split the 96 cells into the two constant-weight bands. Test whether their
# induced hypergraphs contain copies of the cube hypergraphs on Z_32 and Z_64.
def cell(t, H, D, p, suffix):
    s = D-p if suffix else p
    g, v = divmod(t, s)
    return (H-1-g, p+v) if suffix else (g, v)

def carry(V, s, suffix):
    return len(V)-1-sum(V)//s if suffix else sum(V)//s

profiles = set()
for seed in [(1,1,1),(3,3,3),(1,5,5),(3,3,7),(5,5,5),(7,7,7)]:
    for x,y,z in permutations(seed):
        profiles.add(((x+y)//8,(x+z)//8,(y+z)//8,(x+y+z)//8))
print("interior carry profiles:", sorted(profiles), flush=True)

def check_band(H, D, N, suffix, check_map):
    L = N//H
    q, p = divmod(L,D)
    s = D-p if suffix else p
    w = q if suffix else q+1
    assert H*s in (32,64)
    if not w:
        return "zero weight"
    if check_map:
        K = H*s
        T = np.array(list(triples(range(K),3)), dtype=np.int64).T
        cells = np.array([cell(t,H,D,p,suffix) for t in range(K)])
        for ix in ((0,1),(0,2),(1,2),(0,1,2)):
            V = [T[i]%s for i in ix]
            C = carry(V,s,suffix)
            target = cells[sum(T[i] for i in ix)%K]
            B = (sum(cells[T[i],0] for i in ix)+C)%H
            R = (sum(cells[T[i],1] for i in ix)-C*L)%D
            assert np.all(B == target[:,0]) and np.all(R == target[:,1])

    a,b,c = np.array(list(triples(range(s),3)), dtype=np.int64).T
    P,Q,R,S = (carry(V,s,suffix) for V in ((a,b),(a,c),(b,c),(a,b,c)))
    required = set(zip(P.tolist(),Q.tolist(),R.tolist(),S.tolist()))
    assert required <= profiles
    if L > 12*D:
        # All witnesses use coordinates in [1/8,7/8] and every pair/triple
        # sum is >=1/8 from a carry boundary. Round to prescribed residues.
        return f"all {len(a)} residue triples lift (interior witnesses)"
    if suffix:
        a,b,c = a+p,b+p,c+p
    ok = np.zeros(a.shape, dtype=bool)
    # Exact feasibility: choose lifts of the first two residues, then
    # intersect the integer intervals for the third and test its congruence.
    for i in range(w):
        x = a+i*D
        for j in range(w):
            y = b+j*D
            lo = np.maximum(0,np.maximum.reduce((Q*L-x,R*L-y,S*L-x-y)))
            hi = np.minimum(L-1,np.minimum.reduce(((Q+1)*L-1-x,
                            (R+1)*L-1-y,(S+1)*L-1-x-y)))
            ok |= ((x+y)//L == P) & (lo+(c-lo)%D <= hi)
        if ok.all():
            break
    return f"{int(ok.sum())}/{len(ok)} residue triples lift"

for H,D in ((4,24),(1,96)):
    for n in range(7,13):
        N = 1<<n
        results = [check_band(H,D,N,side,n in (11,12)) for side in (False,True)]
        print(f"H={H} D={D} N={N} bands:", *results, sep=" | ", flush=True)

# Independently check the two reference-group maxima from literal subset
# sums. Only a previously certified even-subgroup bound is used as a cut.
previous = 1  # Z_2: zero is forbidden
for N in (4,8,16,32,64):
    cubes = set()
    for x,y,z in triples(range(N),3):
        cubes.add(tuple(sorted({x,y,z,(x+y)%N,(x+z)%N,(y+z)%N,(x+y+z)%N})))
    witness = {i for i in range(N) if i%2 or i%8==4}
    assert not any(all(i in witness for i in e) for e in cubes)
    with Minicard() as sat:
        for e in sorted(cubes,key=lambda e:(len(e),e)):
            sat.add_clause([-i-1 for i in e])
        sat.add_atmost([-i-1 for i in range(N)], N-len(witness)-1)
        if previous is not None:
            sat.add_atmost([i+1 for i in range(0,N,2)],previous)
        # Any larger set has an odd member, which an odd unit can send to 1.
        sat.add_clause([2])
        timer = Timer(40,sat.interrupt)
        timer.start()
        try:
            ans = sat.solve_limited(expect_interrupt=True)
            print("reference group",N,"attained",len(witness),
                  "larger mask:", {False:"UNSAT",True:"SAT",None:"timeout"}[ans],
                  "distinct cube edges",len(cubes),flush=True)
            if ans is True:
                A = {v-1 for v in sat.get_model() if 1<=v<=N}
                assert not any(set(e)<=A for e in cubes)
                print("COUNTEREXAMPLE:",N,sorted(A),flush=True)
        finally:
            timer.cancel()
            timer.join()
        previous = len(witness) if ans is False else None
```
