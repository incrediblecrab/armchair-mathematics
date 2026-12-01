```python
from pathlib import Path
Path("dcsearch.py").write_text(r'''
from math import comb
from fractions import Fraction
import numpy as np
from functools import lru_cache

def dual(n, lower, rank):
    # lower(s) yields (t, multiplicity) for the strict lower elements of s, by type.
    @lru_cache(None)
    def compute(s):
        r=rank(s)
        if r==0: return (1,), (1,)
        f=[0]*(r+1)
        h=[0]*(r+1)
        for t,m in lower(s):
            j=rank(t)
            p=compute(t)[0]
            m*= (-1)**(r-j)
            for i,a in enumerate(p):
                v=m*a
                h[i+r-j]+=v
                for d in range(r-j+1):
                    f[i+d]-=v
        h=[a+b for a,b in zip(h,f)]
        assert h[-1]==0 and h[:-1]==h[-2::-1]
        return tuple(f),tuple(h[:-1])
    return compute(n)[1]

def gamma(h):
    d=len(h)-1
    g=[]
    for j in range(d//2+1):
        g.append(h[j]-sum(comb(d-2*i,j-i)*g[i] for i in range(j)))
    return g

def test(h):
    gs=gamma(h)
    assert min(gs)>=0
    while len(gs)>1 and gs[-1]==0: gs.pop()
    if len(gs)<3: return 1, None
    if len(gs)==3:
        a,b,c=gs
        return float(Fraction(b*b-4*a*c,b*b)), None
    d=len(gs)-1
    # scale to constant and leading coefficients of equal magnitude
    from math import log,exp
    l=(log(gs[0])-log(gs[-1]))/d
    co=[(a/gs[0])*exp(l*i) for i,a in enumerate(gs)]
    roots=np.roots(co[::-1])
    margin=min(abs(roots[i]-roots[j])/max(abs(roots[i]),abs(roots[j])) for i in range(d) for j in range(i))
    if any(abs(z.imag)>1e-6*abs(z) for z in roots):
        return -margin,roots
    return margin,None

@lru_cache(None)
def gauss(n,k,q):
    if k==0 or k==n:return 1
    if k<0 or k>n:return 0
    return gauss(n-1,k-1,q)+q**k*gauss(n-1,k,q)

def hom(r,num):
    return dual(r,lambda j:((k,num(j,k)) for k in range(j)),lambda j:j)

def spaces(r,n,q,aff=False):
    def num(j,k):
        if j==r:j=n
        if aff:
            if k==0:return 1
            return q**(j-k)*gauss(j-1,k-1,q)
        return gauss(j,k,q)
    return hom(r,num)

def partitions(r,group=None):
    if group is None:
        # partitions of [r+1], use upper intervals, hence different computation
        return
''')
import dcsearch as d
best=(1,None)
for r in range(5,19):
    for n in [r,r+1,r+3,r*2]:
        for q in [1,2,3,7,17,101]:
            for aff in ([False,True] if q>1 else [False]):
                h=d.spaces(r,n,q,aff)
                try: t,roots=d.test(h)
                except (OverflowError, ZeroDivisionError):continue
                if t<best[0]:best=t,(r,n,q,aff)
                if roots is not None: print("candidate",r,n,q,aff,roots);raise SystemExit
print("minimum margin",best)
```
