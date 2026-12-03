```python
from fractions import Fraction
from math import comb, factorial, lcm
from time import monotonic
import numpy as np

# Stress the interaction with a full staircase core and a one-part hole.
# For L=(b,...,1), M=(m,), the triangular path equations reduce to
# g[j]=(-1)^j*2^(b-1-j) for j>=2, and C=g[1]=2^(m-1)-2^(b-2).
# The transformed tail is 1+2x+...+(2x)^(b-3), so A=(2x)^(b-2).
def beta(i,j):
    return Fraction(1,(i+j+1)*comb(i+j,i))

def formula(b,m,e,h):
    base = 2**(b-2)*beta(h+b-1,b+e-2)
    X,Y = b+e+h-2,b+e-2
    correction = (h*beta(X,Y)/(X+Y+2)
                  + beta(X,Y+h+1)/(X+Y+h+3))
    return base+(2**(m-1)-2**(b-2))*correction,base

def direct(b,m,e,h):
    s = b+e
    L = tuple(range(s+h,s,-1))+(s,s-1)+tuple(range(b-2,0,-1))
    M = tuple(range(s+h-2,s-2,-1))+(m,)
    cells = [(r,j) for r,x in enumerate(L)
             for j in range(r+(M[r] if r<len(M) else 0),r+x)]
    pos = {p:i for i,p in enumerate(cells)}
    I = [0]
    for i,(r,j) in enumerate(cells):
        req = sum(1<<pos[p] for p in ((r-1,j),(r,j-1)) if p in pos)
        bit = 1<<i
        I += [v|bit for v in I if v&req==req]
    idx = {v:i for i,v in enumerate(I)}
    E = []
    for i in range(len(cells)):
        bit = 1<<i
        pairs = [(j,idx[v|bit]) for j,v in enumerate(I)
                 if not v&bit and v|bit in idx]
        E.append(np.asarray(pairs,dtype=np.intp).T)
    v = np.zeros(len(I),object)
    v[0] = 1
    n = len(cells)
    c = [0]
    for k in range(1,n+1):
        a = v.copy()
        for src,dst in E:
            a[dst] += a[src]
        v = a-v
        c.append(int(v[-1]))
    assert c[1]==1 and c[2]+2==len(I) and min(c[1:])>0
    den = lcm(*range(1,n+1))
    slope = Fraction(sum((-1)**(j-1)*(den//j)*c[j] for j in range(1,n+1)),den)
    p,scale = [c[n]],1
    for j in reversed(range(n)):
        scale *= j+1
        p = [scale*c[j]-j*p[0]]+[x-j*y for x,y in zip(p,p[1:])]+[p[-1]]
    assert p[0]==0 and sum(p)==scale==factorial(n)
    if min(p)<0:
        print("WITNESS",L,M,"negative coefficients",
              [(j,Fraction(x,scale)) for j,x in enumerate(p) if x<0],
              "complete c",c,flush=True)
        raise SystemExit
    return slope,n,min(p[1:])>0

start = monotonic()
checked = total = strict = beyond = 0
for b in range(3,8):
    for m in sorted({1,b-2,b-1}):
        for e,h in ((2,2),(2,9),(9,2),(4,4)):
            actual,n,positive = direct(b,m,e,h)
            predicted,base = formula(b,m,e,h)
            assert actual==predicted,(b,m,e,h,actual,predicted)
            assert Fraction(2**(m-1),2**(b-2))*base<=actual<=base
            checked+=1
            total+=n
            strict+=n*positive
            beyond+=b+e+h>14
print("independent complete strict-chain vectors",checked,
      "width>14",beyond,"nonconstant coefficients",total,"strictly positive",strict,
      "all closed slopes matched",flush=True)

# The exact integrand relative to the beta weight for the clipped shape is
# 1-(1-a)*x^(e-1)*(1-y^(h+1))*(x-y), y=1-x, a=2^(m-b+1).
# It is >=a pointwise, and is equal to a at x=1. For fixed e,
# h -> infinity concentrates the normalized beta measure at x=1.
# At e=2 an upper bound is obtained by keeping just the first positive
# term of the correction, which avoids factorials of exponential size.
b,m,e,h = 128,1,2,2**160
a = Fraction(2**(m-1),2**(b-2))
upper = 1-(1-a)*Fraction(h*(b+h),(h+2*b+1)*(h+2*b+2))
assert a<upper<a*(1+Fraction(1,2**25))
print("explicit near-cancellation family b,m,e,h",b,m,e,h,
      "exact lower full/clipped",a,"exact upper full/clipped",upper,
      "upper/lower < 1+2^-25",flush=True)
for b,m,e,h in ((5,1,2,9),(7,1,9,2),(15,1,2,80)):
    z,t = formula(b,m,e,h)
    print("b,m,e,h",(b,m,e,h),"full slope",z,"full/clipped",z/t,flush=True)
print("seconds",round(monotonic()-start,1),flush=True)
```
