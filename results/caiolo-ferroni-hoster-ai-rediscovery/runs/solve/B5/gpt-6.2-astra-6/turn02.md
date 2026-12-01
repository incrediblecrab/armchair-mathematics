```python
from pathlib import Path
import tempfile
p = Path(tempfile.mkdtemp(prefix="dual_chow_")) / "flags.py"
p.write_text(r'''
import numpy as np
from functools import lru_cache
from math import comb
from itertools import combinations
def ranks(s):
    return [i+1 for i in range(s.bit_length()) if s>>i&1]
def mask(a):
    return sum(1<<(i-1) for i in set(a) if i>0)
def stable(s): return not (s & (s>>1))
@lru_cache(None)
def conedata(r):
    # For rank-selected chains of the cone, split at the first flat containing the apex.
    # Projection to the base gives a chain, with a possible repeated flat at the split.
    d = [[[],[]] for i in range(r+1)]
    for s in range(1<<r):
        a = ranks(s)
        for k in range(len(a)+1):
            b = a[:k]+[j-1 for j in a[k:]]
            t = mask(j for j in b if 0<j<r)
            e = a[k-1] if k else 0
            d[e][0].append(s)
            d[e][1].append(t)
    return [(np.array(x),np.array(y)) for x,y in d]
def cone(f,r,q):
    out = np.zeros(1<<r,dtype=object)
    for e,(s,t) in enumerate(conedata(r)):
        out[s] += f[t]*(q**e)
    return out
def trunc(f,newrank): return f[:1<<(newrank-1)]
def gaussian(n,k,q):
    if q==1: return comb(n,k)
    a=b=1
    for i in range(k):
        a*=q**(n-i)-1
        b*=q**(i+1)-1
    return a//b
def geometry(r,q):
    f=np.empty(1<<(r-1),dtype=object)
    f[0]=1
    for j in range(1,r):
        for s in range(1<<(j-1)):
            i=s.bit_length()
            f[(1<<(j-1))+s]=f[s]*gaussian(r-i,j-i,q)
    return f
def uniform(r,n):
    f=np.empty(1<<(r-1),dtype=object);f[0]=1
    for j in range(1,r):
        for s in range(1<<(j-1)):
            i=s.bit_length()
            f[(1<<(j-1))+s]=f[s]*comb(n-i,j-i)
    return f
def gamma(f,r):
    h=f.copy()
    for i in range(r-1):
        m=h.reshape((-1,2,1<<i))
        m[:,1,:]-=m[:,0,:]
    return [sum(h[len(f)-1-s] for s in range(1<<max(0,r-2)) if stable(s) and s.bit_count()==k) for k in range((r-1)//2+1)]
def score(g):
    # For a quadratic with positive coefficients, score < 1 is an exact discriminant failure.
    if len(g)==3 and g[0]*g[2]:
        return g[1]**2/(4*g[0]*g[2])
    if len(g)<3 or not g[-1]: return float('inf')
    scale=(g[0]/g[-1])**(1/(len(g)-1))
    a=[(v/g[0])*scale**i for i,v in enumerate(g)]
    z=sorted(np.roots(a[::-1]),key=lambda x:x.real)
    if any(abs(x.imag)>1e-6 for x in z): return -max(abs(x.imag) for x in z)
    return min(abs(x/y-1) for x,y in zip(z,z[1:]))
''')
print(p)
exec(p.read_text())
for r in (3,5,6,7,9):
    for q in (1,2,32):
        f=geometry(r,q)
        assert np.all(f==cone(geometry(r-1,q),r-1,q))
        g=gamma(f,r)
        print("PG/Boolean",r,q,g,score(g))
print("U34",gamma(uniform(3,4),3))
```

