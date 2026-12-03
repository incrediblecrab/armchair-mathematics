```python
from itertools import product
from math import comb, prod
from collections import Counter
import numpy as np
from importlib.util import find_spec
from shutil import which

states = tuple(product(range(4), range(3)))
def rots(t): return (t, t[1:]+t[:1], t[2:]+t[:2])
def canon(t): return min(rots(t))
points = [p for p in product(states, repeat=3) if p == canon(p)]
def rank(s): return sum(a+b for a,b in s)
subs = sorted((s for s in points if rank(s)<=5), key=lambda s:(rank(s),s))
def mult(s):
    return len(set(rots(s))) * prod(comb(3,a)*comb(2,b) for a,b in s)
def K(n,j,x):
    return sum((-1)**i*comb(x,i)*comb(n-x,j-i)
               for i in range(max(0,j+x-n),min(j,x)+1))
local = {(x,s): K(3,s[0],x[0])*K(2,s[1],x[1]) for x in states for s in states}
A = np.array([[sum(prod(local[x,y] for x,y in zip(p,r)) for r in set(rots(s)))
               for s in subs] for p in points], dtype=np.int64)
M = np.array(list(map(mult,points)), dtype=np.int64)
W = np.array(list(map(mult,subs)), dtype=np.int64)
assert len(points)==584 and len(subs)==121 and sum(M)==32768
assert np.array_equal(A.T @ (M[:,None]*A),32768*np.diag(W))
g = np.array([1-2*int(any(p[i][0]==3 and p[(i+1)%3][0] in (1,2)
                            for i in range(3))) for p in points])
num = A.T @ (M*g)
assert np.all(num%(2048*W)==0)
k = num//(2048*W)
assert np.array_equal(A@k,16*g) and (k*k)@W==256
print("control singletons (peripheral rank 0 = center):",
      [(s,int(v)) for s,v in zip(subs,k) if rank(s)<=1])
print("control nonzero orbit count:", np.count_nonzero(k))
def shapes(s):
    return ((rank(s)+1)%2,sum(a for a,b in s),sum(b for a,b in s))
print("control support shapes:",sorted({shapes(s) for s,v in zip(subs,k) if v}))
for j in range(6):
    w=[mult(s) for s in subs if rank(s)==j]
    print("rank",j,"orbit sizes",sorted(Counter(w).items()))
def sphere(ws):
    dp=[1]+[0]*256
    for w in ws:
        out=dp.copy()
        for v in range(1,17):
            t=w*v*v
            if t>256: break
            for n in range(t,257): out[n]+=2*dp[n-t]
        dp=out
    return sum(dp)
print("raw rank-5 nodes <=256:",sphere([mult(s) for s in subs if rank(s)==5]))
print("tools",[(m,find_spec(m) is not None) for m in ['fpylll','ortools','z3','pysat','numba','Cython']],
      [(p,which(p)) for p in ['g++','clang++','fplll','sage']])
```
