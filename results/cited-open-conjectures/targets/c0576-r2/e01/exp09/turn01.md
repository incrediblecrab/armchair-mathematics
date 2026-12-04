```python
from math import gcd
from collections import Counter
import sympy as s

# D = a H - sum b_p E_p - sum c_L E_L, on the point-then-line blowup.
# For a strict line, D_before.L=h=a-B_L and N=O(-q)^2.
# Q(t) = -6 chi(-tD) = V t^3 + W t^2 + X t - 6.
T = s.Symbol("t")
def integer_test(V,W,X):
    P = s.Poly.from_list([V,W,X,-6],gens=T,domain=s.ZZ)
    roots = P.intervals(inf=0,eps=s.Rational(1,2))
    ts = {1}
    for (lo,hi),m in roots:
        ts.update(range(max(1,int(lo)-1),int(hi)+3))
    # Every negative component with an integer has one adjacent to a root
    # or starts before 1. This tests beyond t=1 without a scaling cutoff.
    return min(( ((V*t+W)*t+X)*t-6, t) for t in ts), sum(m for _,m in roots)

for q in (2,3,4,5,7,8,9,11):
    n=q*q+1
    N=(q*q*n//2,(q+1)*n,q*q*n//2)
    counts=Counter()
    hits=[]
    closest=None
    for u in range(1,6):
        a,b=n*u,(q+1)*u
        # Empty-flag plane weights must all be on secant planes:
        # they saturate the sum of b on the quadric. Hence v <= q*u.
        for v in range(q*u+1):
            h=tuple(a-j*b-(q+1-j)*v for j in range(3))
            for c1 in range(u+1):
                for c0 in range((v-c1)//q+1):
                    for c2 in range((b-c1)//q+1):
                        c=(c0,c1,c2)
                        if gcd(a,b,v,*c)!=1: continue
                        # Necessary point-plane and line-plane flag tests.
                        if min(h[j]+q*c[j] for j in range(3))<0: continue
                        if q%2:
                            if max((q+1)*(c0+c2),4*c1+(q-1)*(c0+c2))>2*v: continue
                        elif max((q+1)*c1,c1+(q//2)*(c0+c2))>v: continue
                        counts["screened"]+=1
                        V=a**3-n*(b**3+q*v**3)-sum(k*z*z*(3*y+2*q*z) for k,z,y in zip(N,c,h))
                        if V<=0: continue
                        W=-6*a*a+3*n*(b*b+q*v*v)+3*sum(k*z*(z+y) for k,z,y in zip(N,c,h))
                        X=11*a-2*n*(b+q*v)+(2*q-3)*sum(k*z for k,z in zip(N,c))
                        (val,t),nr=integer_test(V,W,X)
                        assert val%6==0
                        counts["V>0"]+=1
                        counts["positive roots="+str(nr)]+=1
                        counts["negative" if val<0 else "zero" if val==0 else "positive"]+=1
                        rec=(val//6,t,(u,v,*c),(V,W,X))
                        if closest is None or rec<closest: closest=rec
                        if val<0: hits.append(rec)
    print("q",q,dict(counts),"least tested signed chi",closest,"first hits",sorted(hits)[:3],flush=True)
```
