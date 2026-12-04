```python
from itertools import combinations
from collections import Counter
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog

def enlarge(S, x):
    return S | sum(1 << (x ^ y) for y in range(32) if S >> y & 1)

lev = [{1}]
for _ in range(5):
    lev.append({enlarge(S,x) for S in lev[-1] for x in range(1,32)
                if not S >> x & 1})
lev = [sorted(L) for L in lev]
rk = {A:k for k,L in enumerate(lev) for A in L}
def sub(A,B): return A&B == A
def ker(n): return sum(1 << x for x in range(32) if (x&n).bit_count()%2 == 0)
normals = (16,1,2,4,8,31)
heavy = {ker(n) for n in normals}
medium = {ker(i^j) for i,j in combinations(normals,2)}
lines = {H&K for H,K in combinations(heavy,2)}
E = lev[5][0]
z = {A:6 if A==E else 4 if A in heavy else 2 if A in medium|lines else 0
     for A in rk}
assert [sum(z[A]!=0 for A in L) for L in lev] == [0,0,0,15,21,1]

# Solve a covering LP, using floats only to propose rational primal or
# dual witnesses. Verify every decision by exact arithmetic.
def cover(total, needs, rows, n):
    if not rows:
        return True, 1, None
    if all(sum(row)*total >= d*n for d,row in zip(needs,rows)):
        return True, F(total,n).denominator, None
    M = np.array(rows,dtype=int)
    sol = linprog(np.ones(n), A_ub=-M, b_ub=-np.array(needs),
                  bounds=(0,None),method="highs")
    assert sol.success
    q = [F(float(x)).limit_denominator(10000) for x in sol.x]
    assert min(q)>=0 and all(sum(v for v,b in zip(q,row) if b)>=d
                             for d,row in zip(needs,rows))
    if sum(q)<=total:
        q[0] += total-sum(q)
        return True,max(x.denominator for x in q),None
    y = [F(-float(x)).limit_denominator(10000) for x in sol.ineqlin.marginals]
    assert min(y)>=0 and all(sum(v for v,row in zip(y,rows) if row[i])<=1
                             for i in range(n))
    forced = sum(d*v for d,v in zip(needs,y))
    assert forced>total
    return False,0,(y,forced)

def label(A):
    return tuple(x for x in range(1,32) if A>>x & 1)
def incident_normals(A):
    return tuple(n for n in range(1,32) if sub(A,ker(n)))

counts, dens, bad = Counter(), Counter(), []
for A in rk:
    k = rk[A]
    if k==5: continue
    ats = [C for C in lev[k+1] if sub(A,C)]
    for B in rk:
        if A==B or not sub(A,B): continue
        at = [C for C in ats if sub(C,B)]
        gs = [G for G in rk if A!=G!=B and sub(A,G) and sub(G,B) and z[G]>z[A]]
        rows = [tuple(int(sub(C,G)) for C in at) for G in gs]
        needs = [z[G]-z[A] for G in gs]
        total = z[B]-z[A]
        assert total>=0
        ok,den,cert = cover(total,needs,rows,len(at))
        counts[k,rk[B],ok]+=1
        if ok: dens[den]+=1
        elif len(bad)<6:
            y,forced=cert
            bad.append((label(A),label(B),total,forced,
                        [(rk[G],incident_normals(G),d,v) for G,d,v in zip(gs,needs,y) if v]))
print("Full PG canonical (V,Q)=(0,-1), exact interval test:",
      {ok:sum(v for (*_,b),v in counts.items() if b==ok) for ok in (True,False)})
print("Infeasible interval rank pairs:",
      sorted(((i,j),v) for (i,j,b),v in counts.items() if not b))
print("Rational witness denominator histogram (max denominator on an interval):",
      sorted(dens.items()))
print("First obstructions, if any: (A,B,budget,forced,positive dual terms)",bad)
```
