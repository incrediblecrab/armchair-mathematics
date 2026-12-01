```python
from math import comb
from functools import lru_cache as memo
from fractions import Fraction
import numpy as np
@memo(None)
def Q(n,k,q):
    if not 0<=k<=n:return 0
    if k==0 or k==n:return 1
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q)
def C(n,k):return comb(n,k) if 0<=k<=n else 0
def calc(m,n,q,p,R): # Tr_R(PG(m-1,q) free-product PG(n-1,p)); p=1 means free matroid
    @memo(None)
    def span(b,k):
        return C((p**b-1)//(p-1) if p!=1 else b,k)-sum(Q(b,i,p)*span(i,k) for i in range(b))
    def less(a,k,b):
        return sum(Q(b,s,p)*span(s,k) for s in range(max(0,k-m+a+1),min(k,b)+1))
    L=[(a,k,0) for a in range(min(m,R)) for k in range(R-a) if less(a,k,n)]
    L += [(m,j,1) for j in range(n+1) if m+j<R]
    L.sort(key=lambda t:sum(t[:2]))
    L.append((m,n,1))
    I=[];H=[];r=[a+k for a,k,_ in L[:-1]]+[R]
    for h,(b,j,s) in enumerate(L):
        inv={h:1};v=r[h]
        for l,(a,k,t) in enumerate(L[:h]):
            if s: z=Q(j,k,p) if t else Q(m,a,q)*less(a,k,j)
            else:z=0 if t else Q(b,a,q)*C(j,k)
            if z:
                for i,u in I[l].items():inv[i]=inv.get(i,0)-z*u
        I.append(inv)
        f=[abs(inv.get(0,0))]+[0]*max(0,v-1)
        for i,u in inv.items():
            for e in range(1,v-r[i]):
                for k,x in enumerate(H[i]):f[e+k]+=abs(u)*x
        H.append(f)
    h=H[-1]
    assert h==h[::-1]
    g=[]
    for i in range((R-1)//2+1):g.append(h[i]-sum(x*C(R-1-2*j,i-j) for j,x in enumerate(g)))
    return h,g
def test(g):
    if len(g)==3:return g[1]**2<4*g[0]*g[2]
    if len(g)==4:
        a,b,c,d=g
        return b*b*c*c-4*a*c**3-4*b**3*d+18*a*b*c*d-27*a*a*d*d<0
    z=np.roots([float(Fraction(v*g[0]**(i-1),g[1]**i)) if i else 1 for i,v in enumerate(g)][::-1])
    return max(abs(x.imag/x.real) for x in z)>1.e-6
def run():
    for R in range(5,19):
        for m in range(2,R):
            for n in {max(2,R-m),R-m+2}:
                for q in (2,7,101,10007):
                    for p in (2,7,101,10007):
                        h,g=calc(m,n,q,p,R)
                        if test(g):print("FOUND",m,n,q,p,R,h,g);return
        print("done",R,flush=True)
run()
```
