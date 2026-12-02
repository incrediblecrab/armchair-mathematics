```python
from fractions import Fraction
from itertools import combinations
from math import comb
import numpy as np

def supporting_quadratics(f):
    out = set()
    for a,b,c in combinations(range(len(f)),3):
        d = 2*(Fraction(f[c]-f[b],c-b)-Fraction(f[b]-f[a],b-a))/(c-a)
        e = Fraction(f[b]-f[a],b-a)-(a+b-1)*d/2
        g = f[a]-a*e-comb(a,2)*d
        if all(g+i*e+comb(i,2)*d<=v for i,v in enumerate(f)):
            t = [120*z for z in (g,e,d)]
            assert all(z.denominator==1 for z in t)
            out.add(tuple(map(int,t)))
    return out

def balanced(t):
    a,b = divmod(t,31)
    return 31*comb(a,2)+a*b

def ceil120(v):
    return -((-v)//120)

def certificate(k):
    n = 31+2*k
    pairs = comb(k,2)
    lo = max(balanced(3*k),pairs-56*k,balanced(3*(155-k))-3255+42*k)
    hi = min(pairs,21*k,comb(155-k,2)-3255+42*k,(42*k*k+11*k*(155-k))//310)
    x = np.arange(lo,hi+1,dtype=np.int64)
    def bound(b,f):
        N,T,M = (3472,112*k,4*(pairs-x)) if b==0 else (2170,56*k,4*x)
        return np.maximum.reduce([a*N+c*T+d*M for a,c,d in supporting_quadratics(f)])
    def score(b,j):
        return 21*n-425*(b+j) if b+j>=2 else 0
    f0 = bound(0,[score(0,j) for j in range(6)])
    f1 = bound(1,[score(1,j) for j in range(5)])
    fixed = (155-k)*(21*n-1275)+k*(21*n-2125)
    dp = ceil120(1024*(f0+f1+120*(fixed+1428*n)))
    emin = ceil120(bound(0,[1,0,0,0,0,0]))
    umin = ceil120(bound(0,[0,1,0,0,0,0]))+ceil120(bound(1,[1,0,0,0,0]))
    amin = np.maximum(1024,4096*(n-85)+64*emin)
    wpmax = 4096*n-64*umin
    # z is the number of ambient planes with a singleton intersection.
    # In the original binary restriction exactly 3472 planes have one
    # binary point, and each toggle spoils 448 of those planes.
    zmin = max(0,3472-448*k)
    bmax = 0 if k>91 else 155*(155-k)//(31*k+155)
    bmin = max(0,155-64*k)
    dmin = None
    for b in range(bmin,bmax+1):
        # b is the number of binary planes F giving missing H,H^sigma.
        # Let J=sum_F (# chosen lines contained in F). Each chosen line
        # is contained in seven binary planes, and each F has seven lines.
        jmax = min(7*b,7*k,k*b)
        jmin = max(0,7*k-7*(155-b),(k-84)*b)
        # Exact identity after removing missing planes and hyperplanes:
        # D = D' - 2 sum_F ((W1'-A)*a_F - A*(v_F-a_F))
        #        + 4 z (W3-A).
        # a_F=8+8*j_F; v_F-a_F>=6, with >=14 for each occupied F.
        # Each occupied F accounts for at most min(7,k) selected lines.
        # Minimize affine estimates in J; 8*amin*J/min(7,k) is a lower
        # bound on the bonus to sum A*(v_F-a_F).
        Jden = max(1,min(7,k))
        def correction(J):
            return (-2*(wpmax-amin)*(8*b+8*J)+12*b*amin
                    + (16*amin*J)//Jden)
        corr = np.minimum(correction(jmin),correction(jmax))
        # d3=W3-A is a flag h-entry, and does not decrease under
        # extensions of the binary core by Theorem 6.2.
        d3 = np.maximum(1456,1616*n-115600+20*emin-16*(b+jmax))
        low = dp+corr+4*zmin*d3
        val = int(low.min())
        if dmin is None or val<dmin:
            dmin = val
    return dmin

res = [certificate(k) for k in range(156)]
print("unresolved k:",[k for k,d in enumerate(res) if d<=0])
print("bounds k<=32:",list(enumerate(res[:33])))
print("smallest positive bound:",min(t for t in res if t>0))
print("certified masks:",sum(comb(155,k) for k,d in enumerate(res) if d>0))
```
