```python
from itertools import combinations, combinations_with_replacement, product
from functools import reduce
from fractions import Fraction
from math import gcd, lcm
from time import monotonic
import numpy as np
from scipy.optimize import linprog

# Search for a proof covering *all exponents*: relax m and w=q-1 to reals.
# Degree ordering costs no generality. For a negative result it suffices to
# exhibit a factor in one of the degree profiles ordered the same way.
E = list(combinations(range(6), 2))
I = np.array([[int(v in e) for e in E] for v in range(6)], dtype=int)
cuts = np.array(list(product(range(3), repeat=6)))
A, B, R = (cuts == 1), (cuts == 2), (cuts == 0)
sgn = B.astype(int) - A
cost = np.stack([B[:,i].astype(int)*(~A[:,j]) + B[:,j].astype(int)*(~A[:,i])
                 for i,j in E], axis=1)

def experiment(k, wmin, seconds):
    start = monotonic()
    # Each row has format (15 edge coefficients, w coefficient, RHS), with <=.
    base = []
    for e in range(15):
        base.append(tuple(int(j == e) for j in range(15)) + (-1, 0))
    base += [(-1,)*15 + (k+5, -k), (0,)*15 + (-1, -wmin)]
    base += [tuple(map(int, I[i]-I[i+1]))+(0,0) for i in range(5)]
    calls = proved = nodes = 0

    def lp(extra):
        nonlocal calls, proved
        calls += 1
        if monotonic()-start > seconds:
            raise TimeoutError
        H = np.array(base + list(extra), dtype=np.int64)
        # Common slack makes this auxiliary minimization always feasible.
        M = np.column_stack((H[:,:-1], -np.ones(len(H))))
        z = linprog([0]*16+[1], A_ub=M, b_ub=H[:,-1], bounds=(0,None), method="highs")
        assert z.success, z.message
        if z.fun < 1e-8:
            return z.x[:16]
        # Verify Farkas incompatibility over the integers, not HiGHS tolerances.
        nz = np.flatnonzero(-z.ineqlin.marginals > 1e-10)
        lam = [Fraction(float(-z.ineqlin.marginals[i])).limit_denominator(10000000)
               for i in nz]
        den = lcm(*(v.denominator for v in lam))
        weights = [int(v*den) for v in lam]
        cert = [sum(t*int(H[i,j]) for t,i in zip(weights,nz)) for j in range(17)]
        assert all(t>=0 for t in weights) and min(cert[:-1])>=0 and cert[-1]<0, cert
        proved += 1
        return None

    # At least k+6 positive edges since sum >= (k+5)w+k. If the
    # r remaining vertices have c components, at least the following
    # number of cross pairs must be missing (minimum at sizes r-c+1,1,...,1).
    missing = 15-(k+6)
    def maxcomp(r):
        if not r: return 0
        return max(c for c in range(1,r+1)
                   if (c-1)*(r-c+1)+(c-1)*(c-2)//2 <= missing)
    cmax = [maxcomp(int(r.sum())) for r in R]
    ds = [d for d in combinations_with_replacement(range(5),6) if sum(d)==2*k]
    feasible = {}
    choices = {}
    for d in ds:
        rows = set()
        for u,s in enumerate(sgn @ d):
            s = int(s)
            # If Tutte fails, lhs <= h-2 by parity. Always h <= cmax.
            rhs = cmax[u]-2+s
            c = tuple(map(int,cost[u]))
            cs = sorted(c)
            slope = sum(cs[:k+5])-s
            if slope>=0 and slope*wmin + k*cs[k+5] > rhs:
                continue
            row = c+(-s,rhs)
            if row not in feasible:
                feasible[row] = lp([row]) is not None
            if feasible[row]:
                rows.add(row)
        choices[d] = sorted(rows)
    print("k",k,"possible rejecting rows per ordered profile",
          [(d,len(choices[d])) for d in ds], "root LPs",calls,flush=True)
    bysize = sorted(ds, key=lambda d:len(choices[d]))
    arrays = {d:np.array(choices[d],dtype=float).reshape(-1,17) for d in ds}

    def visit(path):
        nonlocal nodes
        nodes += 1
        x = lp(path)
        if x is None:
            return True
        xx = np.append(x,-1)
        # Pick an as-yet-unrejected profile. The published f-factor test
        # forces a bad graph into at least one of its listed closed halfspaces.
        for d in bysize:
            if len(choices[d])==0 or (arrays[d]@xx).min()>1e-7:
                return all(visit(path+[row]) for row in choices[d])
        print("RELAXATION SURVIVOR k",k,"w",round(x[-1],8),"m",np.round(x[:-1],6),
              "depth",len(path),flush=True)
        return False

    try:
        result=visit([])
        print("ALL RULED OUT" if result else "relaxation inconclusive",
              "k",k,"nodes",nodes,"LPs",calls,"integer-checked exclusions",proved,
              "sec",round(monotonic()-start,1),flush=True)
    except TimeoutError:
        print("partial tree k",k,"nodes",nodes,"LPs",calls,"integer-checked exclusions",proved,flush=True)

for k,wmin in [(6,4),(5,8)]:
    try:
        experiment(k,wmin,132)
    except TimeoutError:
        print("root filtering timed out",k,flush=True)
```
