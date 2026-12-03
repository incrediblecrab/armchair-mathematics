```python
from itertools import permutations
from collections import Counter, defaultdict
from math import comb, factorial
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog

# h[p] counts projective directions (one pair of opposite linear forms,
# modulo constants). M[b,p] is the sum of the two conjugate coefficients.
P = [(a,b,30-a-b) for a in range(31) for b in range(a,31-a)
     if b <= 30-a-b and (b-a)%3 == (30-a-b-a)%3 == 0]
const = (0,0,30)
Q = [p for p in P if p != const]
def column(p):
    # Coefficients in Z[w], w^2=-1-w; dictionary indexed by y,z exponents.
    f = {(0,0):(1,0)}
    for j,n in enumerate(p):
        for _ in range(n):
            g = defaultdict(lambda:[0,0])
            for (b,c),(u,v) in f.items():
                rots = ((u,v),(-v,u-v),(v-u,-u))
                for key,(s,t) in (((b,c),(u,v)),((b+1,c),rots[j]),
                                  ((b,c+1),rots[-j])):
                    g[key][0] += s
                    g[key][1] += t
            f = g
    return [2*f[b,c][0]-f[b,c][1] for a,b,c in P]
M = np.array([column(p) for p in Q],dtype=np.int64).T
v = np.array([comb(30,a)*comb(30-a,b) for a,b,c in P],dtype=np.int64)
assert len(P)==36 and np.array_equal(column(const),2*v)
i2,i3,it = map(P.index,[(1,1,28),(0,3,27),(0,15,15)])
# A coefficient for any single ordered dual composition is
# (v[b] + M[b] @ h)/3**d.  Noncongruent compositions vanish identically.
def parts(n,lo=1,odd=0,path=()):
    if n==0:
        if odd>=20: yield path
        return
    if odd+n//lo<20: return
    for m in range(lo,n+1):
        yield from parts(n-m,m,odd+(m%2),path+(m,))
cases=defaultdict(list)
for p in parts(30):
    cases[sum(m*(m-1) for m in p),sum(comb(m,3) for m in p)].append(p)
print("profiles, nonconstant profiles, partitions, moment pairs:",
      len(P),len(Q),sum(map(len,cases.values())),len(cases))
print("partitions by odd count:", sorted(Counter(sum(m%2 for m in p)
      for ps in cases.values() for p in ps).items()))
# Relax integrality and minimize the target, omitting target nonnegativity:
# a strictly positive certified optimum suffices even for integral enumerators.
keep=[i for i in range(len(P)) if i not in (i2,i3,it,P.index(const))]
A=-M[keep]/v[keep,None]
E=np.vstack([np.ones(len(Q)),M[i2]/v[i2],M[i3]/v[i3]])
obj=M[it]/v[it]
for d in range(8):
    q=3**d
    tally=Counter()
    vals=[]
    for (u,w),ps in sorted(cases.items()):
        r=linprog(obj,A_ub=A,b_ub=np.ones(len(keep)),A_eq=E,
                  b_eq=[(q-1)//2,q*u/v[i2]-1,q*w/v[i3]-1],
                  bounds=(0,None),method="highs")
        if r.status==2:
            tally["infeasible"]+=len(ps); continue
        if not r.success:
            tally["solver issue"]+=len(ps); continue
        n=(1+r.fun)*v[it]/q
        tally["positive LP" if n>1e-4 else "not excluded"]+=len(ps)
        vals.append((round(n,5),u,w))
    print("rank",d,dict(tally),"smallest relaxed optima",sorted(vals)[:4])
# Print exact data for a small-moment certificate search, independent of LP.
print("target trace, pair trace, triple trace by profile:")
for p,a,b,c in zip(Q,M[it],M[i2],M[i3]):
    print(p,int(a),int(b),int(c))
```
