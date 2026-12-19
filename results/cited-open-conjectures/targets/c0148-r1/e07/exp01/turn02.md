```python
from pathlib import Path
import sys, time
import numpy as np

work = Path("/tmp/wilson13-ckaxhg46")
sys.path.insert(0, str(work))
import generic as g

(work / "scan.py").write_text(r'''
import numpy as np
from itertools import accumulate
from math import comb
import generic as g

def key(v):
    return "_".join(map(str,v))

def dominated(u,v):
    return all(a<=b for a,b in zip(accumulate(u+(0,)*(g.n-len(u))),
                                    accumulate(v+(0,)*(g.n-len(v)))))

def check_generic(v,c):
    D,B = g.DB(v)
    assert np.array_equal(c, (-1)**g.n*c[:,::-1,::-1])
    for u,x in zip(g.parts[g.n],c):
        if not dominated(u,v):
            assert not x.any()
    # Independently check Theorem 6.1. Modulo products of positive-degree
    # symmetric functions only hook Schurs survive, with [e_n]s_(a,1^r)
    # equal to (-1)^(n-1+r) by the power-sum character formula.
    en = np.zeros((B+1,D+1),dtype=object)
    for u,x in zip(g.parts[g.n],c):
        if len(u)==1 or u[1]==1:
            en += (-1)**(g.n+len(u)-2)*x.astype(object)
    product = np.zeros_like(en)
    product[0,0],product[g.n,0] = 1,-1
    for i,r in enumerate(v):
        for j in range(r):
            if (i,j)==(0,0):
                continue
            y = np.zeros_like(en)
            y[:,j:] += product[:,:D+1-j]
            y[i:,:] -= product[:B+1-i,:]
            product = y
    assert np.array_equal(en,product), v

def quotient(c,m):
    L,b,a = c.shape
    B,D = b-1,a-1
    x = np.zeros((L,B*m+D+1),dtype=object)
    for i in range(B+1):
        x[:,i*m:i*m+a] += c[:,B-i,:]
    # Summation divides a power series by 1-q. Check the entire
    # remainder for polynomial division, not just evaluation at q=1.
    for _ in range(g.n):
        x = np.cumsum(x,axis=1,dtype=object)
        assert not x[:,-1].any()
        x = x[:,:-1]
    if g.n%2:
        x = -x
    assert np.array_equal(x,x[:,::-1])
    return x

def summary(v,m,x):
    rows = np.flatnonzero(np.any(x!=0,axis=1))
    shapes = [g.parts[g.n][int(i)] for i in rows]
    maximal = [u for u in shapes if not any(w!=u and dominated(u,w) for w in shapes)]
    bad = np.argwhere(x<0)
    print("priority",v,"m",m,"nonzero Schur polynomials",len(rows),
          "positive scalar coefficients",np.count_nonzero(x>0),"negative",len(bad),
          "diagonal nonzero",bool(x[-1].any()),"maximal survivors",maximal)
    for u in maximal[:2]:
        y = x[g.idx[g.n][u]]
        support = np.flatnonzero(y!=0)
        print(" maximal",u,"support endpoints",support[[0,-1]].tolist(),
              "coefficients on interval",y[support[0]:support[-1]+1].tolist())
    for i,d in bad[:3]:
        print(" CANDIDATE",v,m,g.parts[g.n][int(i)],int(d),int(x[i,d]))
''')
import scan

start = time.monotonic()
residues = []
for p in g.primes:
    residues.append(g.recover(p))
    print("finished modulus",p,"elapsed",round(time.monotonic()-start,1),flush=True)

p,r,s = g.primes
exact = {}
for v in g.todo:
    k = scan.key(v)
    a,b,c = (z.pop(k).astype(np.int64) for z in residues)
    x = a - (a>p//2)*p
    if not (np.array_equal(x%r,b) and np.array_equal(x%s,c)):
        x = a+p*((b-a)%r*pow(p,-1,r)%r)
        x -= (x>p*r//2)*(p*r)
        if not np.array_equal(x%s,c):
            h = ((c-x%s)%s*pow(p*r,-1,s)%s).astype(object)
            x = x.astype(object)+h*(p*r)
            x -= (x>p*r*s//2)*(p*r*s)
    assert all(np.array_equal(x%mod,y) for mod,y in zip(g.primes,(a,b,c)))
    scan.check_generic(v,x)
    exact[k] = x
np.savez_compressed(work/"exact.npz",**exact)
print("exact generic arrays",len(exact),"nonzero integer entries",
      sum(np.count_nonzero(x) for x in exact.values()),
      "largest absolute entry",max(int(np.abs(x).max()) for x in exact.values()),flush=True)
for v,m in g.priority:
    scan.summary(v,m,scan.quotient(exact[scan.key(v)],m))
```
