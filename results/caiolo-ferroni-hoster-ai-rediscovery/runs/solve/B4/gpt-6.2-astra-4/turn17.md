```python
from functools import cache
from itertools import combinations
from math import factorial
import numpy as np, time
@cache
def recipe(r):
    st=[s for s in range(1<<max(0,r-2)) if not (s&(s<<1))]
    row=[]
    for t in st:
        c=[0]*((r-1)//2+1)
        for s in st:
            if s&t==t:c[s.bit_count()]+=(-1)**((s^t).bit_count())
        spans=[];start=0
        for j in range(1,r+1):
            spans.append((start,j))
            if t & (1<<(j-1)):start=j
        row.append((spans,c))
    return row
def gamma(a):
    r=len(a);n=sum(a);p=[0]
    for v in a:p.append(p[-1]+v)
    f=[0]*((r-1)//2+1)
    # n! * product(1 / block prefix sum), omitting the common positive product(a_i)
    for spans,c in recipe(r):
        den=1
        for u,v in spans:den*=p[v]-p[u]
        val,rem=divmod(factorial(n),den);assert not rem
        for j,b in enumerate(c):f[j]+=val*b
    return tuple(f)
def scan(r,n):
    L=np.full((r-1)//2,-np.inf);U=-L;bad=None
    for cuts in combinations(range(1,n),r-1):
        a=tuple(j-i for i,j in zip((0,)+cuts,cuts+(n,)))
        g=gamma(a); roots=np.roots(g[::-1])
        if max(abs(roots.imag))>1.e-6:return "nonreal chain",a,g
        roots=np.array(sorted(roots.real));L=np.maximum(L,roots);U=np.minimum(U,roots)
    return 'compatible' if np.all(L[:-1]<U[1:]) else 'incompatible',list(zip(L[:-1].round(5),U[1:].round(5)))
t0=time.time()
for n in range(8,19):
    print(n,[(r,scan(r,n)) for r in range(5,min(n,12)+1)],flush=True)
    if time.time()-t0>165:break
```
