```python
import math, itertools, functools, fractions, random
import numpy as np
from math import comb, factorial
from functools import cache
from pathlib import Path
src = '''
import math, itertools, functools, fractions, random
import numpy as np
from math import comb, factorial, prod
from functools import cache

def gamma(h):
    d=len(h)-1
    assert h==h[::-1]
    g=[]
    for i in range(d//2+1):
        g.append(h[i]-sum(g[j]*comb(d-2*j,i-j) for j in range(i)))
    return g

def score(h):
    g=gamma(h)
    if len(g)<3: return 0
    roots=np.roots([float(v/max(g)) for v in reversed(g)])
    return max(abs(w.imag)/(1e-50+abs(w)) for w in roots)

# H summing on first step with the *last* rank gap unweighted instead:
# all flags start with an arbitrary first flat F0; later gaps weighted.
# implement using upper intervals: B([s,t]) is sum of products of gap weights
# along chains starting at s and ending at t; H=sum |mu(s,w)| B(w,t).
# When lower intervals known instead, use penultimate flat H recurrence.
def addgap(out,p,a,d):
    for i,b in enumerate(p):
        for j in range(i+1,i+d):
            out[j]+=a*b

def upper_chow(r, groups):
    # groups(k) yields (j,m), sums of |mu(bottom,F)| over flats with
    # upper interval type j of rank j (integers indexed by rank)
    B=[[1]]
    for k in range(1,r+1):
        out=[0]*k
        for j,m in groups(k):
            addgap(out,B[j],m,k-j)
        B.append(out)
    out=B[r].copy()
    for j,m in groups(r):
        for i,b in enumerate(B[j]):out[i]+=m*b
    return out

@cache
def c1(n,k):
    if n==0:return int(k==0)
    if not 0<k<=n:return 0
    return c1(n-1,k-1)+(n-1)*c1(n-1,k)

def partition(r):
    return upper_chow(r,lambda k: [(j,c1(k+1,j+1)) for j in range(k)])
def gaussian(n,k,q):
    if not 0<=k<=n:return 0
    return prod(q**i-1 for i in range(n-k+1,n+1))//prod(q**i-1 for i in range(1,k+1))
def pg(r,q):
    return upper_chow(r,lambda k: [(j,gaussian(k,j,q)*q**comb(k-j,2)) for j in range(k)])
'''
Path('duals.py').write_text(src)
from duals import *
for r in (5,8,12,16,24):
 for name,h in [('partition',partition(r)),('PG2',pg(r,2)),('PG7',pg(r,7))]:
    g=gamma(h)
    print(r,name,score(h), [round(g[i]**2/(g[i-1]*g[i+1]),2) for i in range(1,len(g)-1)][:8])
```

