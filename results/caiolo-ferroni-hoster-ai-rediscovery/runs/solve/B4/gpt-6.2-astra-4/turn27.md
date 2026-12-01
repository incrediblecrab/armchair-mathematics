```python
from fractions import Fraction
import numpy as np
def rec(n,q):
    F=[np.array([1.])];A=F
    for m in range(1,n):
        pad=lambda f: np.pad(f,(0,m+1-len(f)))
        f=[pad(v) for v in F];a=[np.roll(pad(v),1) for v in A]
        A=[q**k*sum(f[k:],np.zeros(m+1)) for k in range(m+1)]
        F=[v+q**k*sum(a[:k],np.zeros(m+1)) for k,v in enumerate(A)]
    return A,F
def le(a,b): # zeros of a interleaved by b, b has rightmost
    if len(a)==len(b):return all(u<=v+1.e-7 for u,v in zip(a,b)) and all(v<=u+1.e-7 for u,v in zip(a[1:],b))
    return len(b)==len(a)+1 and le([-1.e100]+list(a),b)
for n in [5,6,7]:
    A,F=rec(n,.8)
    d={}
    for name,lst in [('A',A),('F',F)]:
        for i,p in enumerate(lst):
            if any(p):d[name+str(i)]=sorted(np.roots(np.trim_zeros(p,'b')[::-1]).real)
    print(n)
    for name,a in d.items():
        print(name,','.join(k for k,b in d.items() if not(le(a,b) or le(b,a))))
```
