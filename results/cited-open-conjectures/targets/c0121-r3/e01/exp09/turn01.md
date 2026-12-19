```python
from math import comb
from fractions import Fraction
from itertools import product
import numpy as np

def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def grid(r, s, t, I, J, m):
    # u,v count y choices in (y+d)^i,(y+b)^j. Before the
    # (1+b)^I(1+d)^J factors, the b,d degrees are m-v,m-u.
    H = [[0]*(m+1) for _ in range(m+1)]
    for i in range(min(r, m)+1):
        for j in range(min(s, m-i)+1):
            l = m-i-j
            w = (C(r,i)*C(s,j)*C(t,l)*C(r+t-i-l,I-i-l)
                 *C(s+t-j-l,J-j-l))
            if w:
                for u in range(i+1):
                    for v in range(j+1):
                        H[u][v] += w*C(i,u)*C(j,v)
    if not H[0][0]:
        return None
    dtype = np.int64 if H[0][0]*(1 << (I+J+m)) < 2**63 else object
    base = np.outer(np.array([C(I,b) for b in range(I+1)],dtype=dtype),
                    np.array([C(J,d) for d in range(J+1)],dtype=dtype))
    A = np.zeros((m+1,I+m+1,J+m+1),dtype=dtype)
    for u in range(m+1):
        for v in range(m-u+1):
            if H[u][v]:
                A[u+v,m-v:m-v+I+1,m-u:m-u+J+1] += H[u][v]*base
    return A

def run():
    params = [(r,s,t) for r,s,t in product(range(1,5),repeat=3)
              if r <= s and r+s+t <= 9]
    print("power triples:",len(params), "r<=s by symmetry",flush=True)
    for m in range(2,10):
        slices = triples = normfails = 0
        best = normbest = None
        for r,s,t in params:
            if r+s+t < m:
                continue
            for I,J in product(range(r+t+1),range(s+t+1)):
                A = grid(r,s,t,I,J,m)
                if A is None:
                    continue
                slices += int(np.any(A!=0,axis=0).sum())
                fallen = np.zeros(A.shape[1:],dtype=bool)
                for k in range(1,m+1):
                    bad = fallen & (A[k] > A[k-1])
                    if bad.any():
                        B,D = map(int,np.argwhere(bad)[0])
                        print("NONUNIMODAL", (r,s,t,I,J,m,B,D),
                              A[:,B,D].tolist(),flush=True)
                        return
                    fallen |= A[k] < A[k-1]
                for k in range(1,m):
                    good = (A[k-1]!=0) & (A[k+1]!=0)
                    B,D = np.nonzero(good)
                    triples += len(B)
                    for b,d,x,y,z in zip(B,D,A[k-1][good].tolist(),
                                         A[k][good].tolist(),A[k+1][good].tolist()):
                        p,q = y*y,x*z
                        if p < q:
                            print("NONLC", (r,s,t,I,J,m,int(b),int(d),k),
                                  A[:,b,d].tolist(), flush=True)
                            return
                        if best is None or p*best[1]<q*best[0]:
                            best=(p,q,(r,s,t,I,J,m,int(b),int(d),k),
                                  A[:,b,d].tolist())
                        pn,qn = p*k*(m-k),q*(k+1)*(m-k+1)
                        normfails += pn < qn
                        if normbest is None or pn*normbest[1]<qn*normbest[0]:
                            normbest=(pn,qn)
        print("m,slices,interior triples:",m,slices,triples,
              "min LC ratio and witness:",
              (str(Fraction(*best[:2])),best[2:]) if best else None,
              "binomial-normalized failures/min:",normfails,
              str(Fraction(*normbest)) if normbest else None,flush=True)
run()
```
