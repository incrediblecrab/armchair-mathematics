```python
from itertools import product
from math import comb, isqrt
from collections import Counter
import numpy as np
from scipy.optimize import linprog

def K(n, k, j):
    return sum((-1)**i * comb(k,i) * comb(n-k,j-i)
               for i in range(max(0,j-n+k), min(k,j)+1))

# Preliminary pruning for the short-vector search.  Congruences + norm
# imply |F|=8.  Average the Fourier expansion over within-weight
# permutations and keep its odd part, which is still bounded by 8.
# Round an LP dual to an *integer* upper certificate, paying for every
# residual with |a_S| <= 8.  Only exact integer bounds prune instances.
def run(m):
    r = (2,3,4)
    T = list(product(*(range(n+1) for n in m)))
    def mult(t): return comb(m[0],t[0])*comb(m[1],t[1])*comb(m[2],t[2])
    def cost(t): return sum(x*y*y for x,y in zip(t,r))
    W = sum(mult(t)*abs(sum(y*(n-2*x) for x,y,n in zip(t,r,m))) for t in T)
    Ds = sorted({cost(t) for t in T if sum(t)<=4 and (128**2)*cost(t)<W**2})
    tally = Counter()
    openD = []
    for D in Ds:
        U = [u for u in T if sum(u) in (1,3) and cost(u)<=D]
        if not U:
            tally["empty"]+=1
            continue
        M = np.array([[K(m[0],t[0],u[0])*K(m[1],t[1],u[1])*K(m[2],t[2],u[2])
                       for u in U] for t in T], dtype=np.int64)
        c = np.array([mult(u)*sum(x*y for x,y in zip(u,r)) if sum(u)==1 else 0
                      for u in U], dtype=np.int64)
        A = np.vstack((M,-M))
        sol = linprog(-c, A_ub=A, b_ub=np.full(len(A),8), bounds=(None,None))
        assert sol.success
        B = 2**20
        y = np.rint(-sol.ineqlin.marginals*B).astype(np.int64)
        assert np.min(y)>=0
        # The unknown for orbit u is its mean a_S, of absolute value <= 8.
        upper = 8*(sum(map(int,y))+sum(map(abs,map(int,c*B-A.T@ y))))
        if upper < B*(isqrt(64*D)+1):
            tally["dual"]+=1
        else:
            openD.append((D,isqrt(64*D)+1,round(-sol.fun,3)))
    return len(Ds),dict(tally),openD

for i in range(1,6):
    for j in range(1,7-i):
        m=(i,j,7-i-j)
        n,t,o=run(m)
        print(m,n,t,"unpruned (D,target,LP):",o)
```
