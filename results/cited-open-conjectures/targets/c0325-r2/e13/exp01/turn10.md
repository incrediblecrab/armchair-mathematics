```python
from itertools import combinations, permutations
from collections import Counter
from time import monotonic
import numpy as np
from pysat.solvers import Solver

cases = [
    (8, [32799,32864,33664,35840,45056,49152,289,546,16420,4136,1072,577,194,8260,16456,2128,21633,26882,6660,9736,1284,2184,4416,8352,16912,2049,8193,1026,4098,132,264,144,272,4112,8208,2080,1088]),
    (8, [32799,32864,33664,35840,45056,49152,545,1058,16420,168,8240,2113,578,324,16456,4176,21633,26882,6660,9736,1296,2192,4384,8384,16912,257,8193,130,4098,132,1028,8196,264,2056,4104,2080,1088]),
    (9, [65567,65568,65600,65920,67072,71680,90112,98304,32865,290,164,16424,8240,1090,580,4168,2128,43650,54532,769,1153,2312,3104,4240,4640,8512,9224,12289,16576,16912,18433,4098,16386,2052,8196,136,520,32776,272,1040,32784]),
    (9, [65567,65568,65600,66432,68608,77824,81920,98304,225,2082,548,32808,1072,8258,324,16456,4176,54402,6664,9480,10372,18704,41488,1600,4384,16897,24608,33025,34880,1025,2049,4097,8193,258,514,1028,4100,16388,32772,136,144]),
]

def bits(x):
    while x:
        t = x & -x
        yield t.bit_length()-1
        x -= t

def restriction(V, ids):
    out = {sum(1 << j for j,i in enumerate(ids) if v >> i & 1) for v in V}
    return sorted(v for v in out if v.bit_count() >= 2)

def melchior(V,n):
    M = np.arange(1 << n)
    pop = np.array([i.bit_count() for i in range(1 << n)], dtype=np.int16)
    slack = np.where(pop >= 2, -3, 0).astype(np.int16)
    for v in V:
        k = pop[M & v]
        slack += np.where(k >= 2, 3-k+pop*(k == pop), 0)
    where = np.flatnonzero(slack < 0)
    if not len(where):
        return 0, None
    s = min(map(int, where), key=lambda x:(x.bit_count(),x))
    return len(where), (list(bits(s)), int(slack[s]))

def signs(V,n):
    L = {}
    for v in V:
        for i,j in combinations(bits(v),2):
            assert (i,j) not in L
            L[i,j] = v
    assert len(L) == n*(n-1)//2
    var = {}; cnf = []; nv = 0; reor = {}
    for i,j,k in combinations(range(n),3):
        val = 0
        if not (L[i,j] >> k & 1):
            nv += 1
            val = nv
            # Reorienting individual normals acts on triple signs by these
            # incidence vectors. Fix only linearly independent sign choices.
            m = (1 << i) | (1 << j) | (1 << k)
            while m:
                p = m.bit_length()-1
                if p not in reor:
                    reor[p] = m
                    cnf.append([val])
                    break
                m ^= reor[p]
        for a,b,c in permutations((i,j,k)):
            var[a,b,c] = -val if ((a>b) ^ (b>c) ^ (a>c)) else val
    def product_sign(x,y):
        nonlocal nv
        if not x or not y:
            return 0
        nv += 1
        t = nv
        cnf.extend(([-t,-x,y],[-t,x,-y],[t,x,y],[t,-x,-y]))
        return t
    for p in range(n):
        for a,b,c,d in combinations((i for i in range(n) if i!=p),4):
            ts = [product_sign(var[p,a,b],var[p,c,d]),
                  -product_sign(var[p,a,c],var[p,b,d]),
                  product_sign(var[p,a,d],var[p,b,c])]
            ts = [t for t in ts if t]
            if ts:
                cnf.extend((ts,[-t for t in ts]))
    with Solver(name="cadical195", bootstrap_with=cnf) as solver:
        sat = solver.solve()
        sig = None
        if sat:
            model = set(solver.get_model())
            sig = ''.join('0' if not var[T] else '+' if var[T] in model else '-'
                          for T in combinations(range(n),3))
    return sat, nv, len(cnf), sig

def rational_flats(P):
    V = set()
    for a,b in combinations(P,2):
        l = (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
        assert any(l)
        V.add(sum(1<<i for i,u in enumerate(P) if sum(x*y for x,y in zip(l,u))==0))
    return sorted(V)

control = [(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,0,1),(0,1,1),(1,1,1)]
fano = {sum(1<<(x-1) for x in {a,b,a^b}) for a,b in combinations(range(1,8),2)}
assert signs(rational_flats(control),7)[0] and not signs(fano,7)[0]

start = monotonic()
unsat = []
for j,(b,V) in enumerate(cases):
    n = 8+b
    bad, witness = melchior(V,n)
    sat,nv,nc,sig = signs(V,n)
    print("diagram",j,"b",b,"violating Melchior subsets",bad,"smallest",witness,
          "rank-three bracket SAT",sat,"variables",nv,"clauses",nc,flush=True)
    if sat:
        print("signs in lex triple order:",sig,flush=True)
    else:
        unsat.append(j)

for j in unsat:
    b,V = cases[j]
    ids = list(range(8+b))
    for k in reversed(ids.copy()):
        sub = [i for i in ids if i!=k]
        if not signs(restriction(V,sub),len(sub))[0]:
            ids = sub
    core = restriction(V,ids)
    hist = Counter(v.bit_count() for v in core)
    sat,nv,nc,_ = signs(core,len(ids))
    assert not sat
    print("diagram",j,"deletion-minimal nonorientable restriction on original labels",ids,
          "compressed flats of size >=3",[list(bits(v)) for v in core if v.bit_count()>=3],
          "multiplicities",dict(sorted(hist.items())),
          "reduced CNF",nv,nc,flush=True)
print("elapsed",round(monotonic()-start,1),flush=True)
```
