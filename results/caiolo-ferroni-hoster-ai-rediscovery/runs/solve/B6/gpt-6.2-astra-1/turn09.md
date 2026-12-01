```python
from functools import cache
from math import comb
from fractions import Fraction
import numpy as np

# A flat of the rank-n Dowling geometry Q_n(g) consists of a zero block
# and k nonzero blocks, each labelled by group elements up to translation.
# Contracting the flat leaves Q_k(g). This persists under top truncation.
@cache
def W(n,k,g):
    if k<0 or k>n:return 0
    if n==0:return int(k==0)
    return W(n-1,k-1,g)+(1+g*k)*W(n-1,k,g)
@cache
def H(n,r,g):
    # Upper-interval recursion obtained by applying Prop 4.6 to the top
    # augmentation and then Prop 5.6: [j]_x = 1+x+...+x^(j-1).
    # H=(-1)^(r+1)[r]_x + sum_{0<F<1} (-1)^(j+1)[j+1]_x H(M/F).
    h=[(-1)**(r+1)]*r
    for j in range(1,r):
        mult=(-1)**(j+1)*W(n,n-j,g)
        for i,b in enumerate(H(n-j,r-j,g)):
            v=b*mult
            for k in range(i,i+j+1):h[k]+=v
    return tuple(h)
def gamma(h):
    d=len(h)-1;a=[]
    for j in range(d//2+1):
        a.append(h[j]-sum(comb(d-2*i,j-i)*a[i] for i in range(j)))
    return a
def margin(a):
    if len(a)==3:
        A,B,C=a
        return float(Fraction(B*B-4*A*C,B*B))
    from math import log,exp
    d=len(a)-1
    t=(log(a[0])-log(a[-1]))/d
    zs=np.roots([exp(log(a[i])-log(a[0])+i*t) for i in range(d,-1,-1)])
    sep=min(abs(x-y)/max(abs(x),abs(y)) for i,x in enumerate(zs) for y in zs[:i])
    return float(-sep if any(abs(x.imag)>abs(x)*1e-6 for x in zs) else sep)

assert H(5,5,1)==(120,1440,3000,1440,120)
best={}
for r in range(5,27):
    for n in [r,r+1,r+5,2*r,3*r]:
        for g in [1,2,7,101,2**32]:
            a=gamma(H(n,r,g));m=margin(a)
            if r not in best or m<best[r][0]:best[r]=(round(m,6),n,g)
            if m<0:print("candidate",r,n,g,a);raise SystemExit
print(best)
```
