```python
from math import comb
from itertools import product, islice
import numpy as np
import sympy as sp

def coefficient(k, u, v, i, j):
    if i > u or j > v:
        return 0
    if u+v <= 3:
        return int((u,v)==(i,j))
    # Truncated Boolean Mobius inversion, summed over the orbit (u,v).
    return ((-1)**(3-i-j) * comb(u+v-i-j-1, 3-i-j)
            * comb(k-i, u-i) * comb(6-k-j, v-j))

for k in range(7):
    orbit = sorted(product(range(k+1),range(7-k)),key=lambda o:(sum(o),o))
    low = [o for o in orbit if sum(o)<=3]
    N = np.array([comb(k,u)*comb(6-k,v) for u,v in orbit],dtype=np.int64)
    M = np.array([[coefficient(k,u,v,i,j) for i,j in low] for u,v in orbit],dtype=np.int64)
    W = np.array([3**(6-u-v) for u,v in orbit],dtype=np.int64)
    A = np.array([4*(v-u)-(6-2*k) for u,v in orbit],dtype=np.int64)
    L = len(low)
    best = None
    good = 0
    triples = [o for o in low if sum(o)==3]
    for small in product(*(range(1+int(t)) for t in N[:L-len(triples)])):
        x = dict(zip(low,small))
        # Consequences of diagonal cubic interpolation at 0,1/4,1:
        # g(empty)=0, exactly five positive pairs, and one or two positive singles.
        # These filters are not needed for correctness: below we instead use only
        # exact mass constraints to filter the complete enumeration.
        stream = product(*(range(1+int(t)) for t in N[L-len(triples):L]))
        rows = np.array([small+r for r in stream],dtype=np.int64)
        if rows @ (W@M) is None:
            raise AssertionError
        sel = rows @ (W@M) == 1024
        if not np.any(sel):
            continue
        X = rows[sel] @ M.T
        X = X[np.all((0<=X)&(X<=N),axis=1)]
        if len(X):
            good += len(X)
            scores = X @ (A*W)
            assert np.all(scores%192==0)
            m = int(max(scores))//192  # 16 times the normalized signed derivative
            best = m if best is None else max(best,m)
    print("k", k, "integral orbit profiles",good,"sharp orbit upper bound /16:",best,flush=True)
    if k in (2,3):
        a,b,c,d,e=sp.symbols('a b c d e')
        val={(0,0):0,(1,0):0,(0,1):a if k==2 else 2,
             (2,0):0,(1,1):0 if k==2 else 2,(0,2):5 if k==2 else 3}
        val.update(dict(zip(triples,(b,c,d,e))))
        X = M@np.array([val[o] for o in low],dtype=object)
        print(" candidate above 24/16, triple variables", [(o,val[o]) for o in triples])
        print(" high counts",[(o,sp.expand(x),int(t)) for o,x,t in zip(orbit,X,N) if sum(o)>3])
        print(" bias equation",sp.expand(W@X-1024),"= 0")

def g(t):
    x,y,z,w = [(t>>i)&1 for i in range(4)]
    return (1-x)*(1-y)*(z+w-z*w)+x*y*z*w
B=[sum(3**(5-t.bit_count())*(g(t|(1<<i))-g(t)) for t in range(64) if not t>>i&1)
   for i in range(6)]
print("witness B",B,"mass",sum(3**(6-t.bit_count())*g(t) for t in range(64)))
```
