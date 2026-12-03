```python
from itertools import product
from fractions import Fraction as F
from math import gcd

D = 64
def ten(p, sig):
    z, *rs = sig
    t = D-p
    w = t if z else p
    a = [p**(3-r)*t**r for r in rs]
    b = [t**(3-r)*p**r for r in rs]
    m = [D**3-i-j for i,j in zip(a,b)]
    k = [(D-w)*i-w*j for i,j in zip(a,b)]
    Q = w*D**6 + sum(k[i]*m[(i+1)%3] for i in range(3))
    L = abs(D**6-sum((a[i]+b[i])*m[(i+1)%3] for i in range(3)))
    for i,r in enumerate(rs):
        for v,c in ((p,3-r),(t,r)):
            if not c: continue
            da, db = a[i]//v, -b[i]//(D-v)
            deriv = ((D-w)*da-w*db)*m[(i+1)%3]-k[i-1]*(da+db)
            L += c*abs(deriv)
    return Q, L*D   # common denominator D^7

def at_target(points, x):
    byq = {}
    for q,l,g in points:
        if q not in byq or l>byq[q][0]: byq[q]=(l,g)
    H=[]
    for q,(l,g) in sorted(byq.items()):
        while len(H)>=2:
            a,b,_=H[-2]; c,d,_=H[-1]
            if (d-b)*(q-c)>(l-d)*(c-a): break
            H.pop()
        H.append((q,l,g))
    for (a,b,g),(c,d,h) in zip(H,H[1:]):
        if a<=x<=c: return F(b*(c-x)+d*(x-a),c-a), (g,h)
    raise ValueError(x)

sigs=list(product(range(2), range(4), range(4), range(4)))
best=(F(0),None)
for p in range(1,D):
    N=D**7
    pts=[(0,0,'zero'),(N,0,'one')]
    for sig in sigs:
        q,l=ten(p,sig)
        assert 0<=q<=N
        pts.extend([(q,l,(sig,0)),(N-q,l,(sig,1))])
    gain,pair=at_target(pts,p*N//D)
    gain/=N
    if gain>best[0]: best=(gain,(p,pair))
    if gain**2>5: print("WIN",p,gain,pair)
print("maximum",best,float(best[0]),"gap squared",5-best[0]**2)
```
