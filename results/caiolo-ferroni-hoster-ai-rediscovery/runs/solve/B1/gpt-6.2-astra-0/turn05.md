```python
from math import comb
from functools import lru_cache as memo
from fractions import Fraction
import numpy as np
@memo(None)
def Q(n,k,q):
    if k==0 or k==n:return 1
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q)
def check(h):
    r=len(h)
    g=[]
    for i in range((r-1)//2+1):g.append(h[i]-sum(x*comb(r-1-2*j,i-j) for j,x in enumerate(g)))
    if len(g)<3:return None
    if len(g)==3:return (g[1]**2-4*g[0]*g[2]<0,g)
    if len(g)==4:
        a,b,c,d=g
        return (b*b*c*c-4*a*c**3-4*b**3*d+18*a*b*c*d-27*a*a*d*d<0,g)
    roots=np.roots([float(Fraction(v*g[0]**(i-1),g[1]**i)) if i else 1 for i,v in enumerate(g)][::-1])
    if max(abs(x.imag/x.real) for x in roots)>1.e-6:
        import sympy as sp
        pol=sp.Poly.from_list(g[::-1],sp.Symbol('t')).sqf_part()
        return (pol.count_roots(-sp.oo,sp.oo)<pol.degree(),g)
    return False,g
def solve(d,b,n,q,R): # q-cone of dimension d over rank b uniform on n, truncated to R
    @memo(None)
    def flats(D,B,N,i,j):
        return Q(D,i,q)*q**((D-i)*j)*(comb(N,j) if j<B else 1)
    @memo(None)
    def mu(D,B,N,r):
        if not r:return 1
        return -sum(flats(D,B,N,i,j)*mu(i,j,j if j<B else N,i+j)
                   for i in range(min(D,r-1)+1) for j in range(min(B,r-1-i)+1))
    @memo(None)
    def H(D,B,N,r):
        if not r:return (1,)
        h=[abs(mu(D,B,N,r))]+[0]*(r-1)
        for i in range(min(D,r-2)+1):
            for j in range(min(B,r-2-i)+1):
                # contraction by graph with kernel dim i and projected flat rank j is again cone:
                # if j=B, only kernel remains; if j<B, base U_{B-j,N-j}.
                c=flats(D,B,N,i,j)*abs(mu(D-i,B-j,N-j if B>j else 0,r-i-j))
                for k,v in enumerate(H(i,j,j if j<B else N,i+j)):
                    for t in range(1,r-i-j): h[k+t]+=c*v
        return tuple(h)
    return H(d,b,n,R)
def run():
    for r in range(5,16):
        for d in range(1,r+1):
            for b in sorted({max(1,r-d),max(1,r+2-d),r}):
                for q in (2,7,101,10007):
                    for n in sorted({b,b+1,2*b,max(b,q),max(b,(q+1)//2)}):
                        h=solve(d,b,n,q,r)
                        if h!=h[::-1]:print("ERROR",r,d,b,n,q,h);return
                        result,g=check(h)
                        if result:print("FOUND",r,d,b,n,q,h,g,flush=True);return
        print("done",r,flush=True)
run()
```

