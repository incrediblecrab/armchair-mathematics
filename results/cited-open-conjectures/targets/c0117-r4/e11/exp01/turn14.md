```python
from collections import defaultdict, Counter
from fractions import Fraction
from math import factorial, prod
import sympy as sp

# For the (theta,phi)=(0,1) allocation, write z_r=sum_p e_r(p) f^p L S(p).
# In column-height coordinates, c=p_k and j=k-1. For lower-width endpoints
# let X=f^{T(mu)}/f^mu-1, with probability (f^mu)^2/L. Then
# S(p)=s+1-E[X^2]+(1+2E[X])*G(p)-(1+E[X])*J(p),
# G=f^{T(p)}/f^p-1 and J=(A*Bw)_p/f^p. In particular J=0 for c>=2.
# Test whether all negative endpoint contributions are confined to c<j,
# and whether this shape restriction is sharp, uniformly in j.

j,s,u,v = sp.symbols("j s u v", integer=True, positive=True)
# log(x/(x+1)) is concave. For lower shapes the real balanced column
# heights maximize the hook product; its telescoped value gives Xmax.
# For upper shapes with c>=j, (s-j^2,j,...,j) majorizes all endpoints
# and minimizes the hook product, giving Gmin.
Xmax = (s+1)*s/(s+j*j)-1
t = s-j*j+j
Gmin = (s+1)*t/(2*(t+1))-1
def shifted_certificate(expr, start):
    num, den = sp.fraction(sp.factor(expr))
    coeffs = []
    for z in (num,den):
        p = sp.Poly(z.subs(s,start+v).subs(j,2+u),u,v)
        assert all(a>=0 for a in p.coeffs()) and p.nth(0,0)>0
        coeffs.append((len(p.terms()),p.nth(0,0),min(p.coeffs())))
    return coeffs
print("2*Gmin-Xmax > 0 for j>=2, s>=j(j+1):",
      shifted_certificate(2*Gmin-Xmax,j*(j+1)))
# Thus (2G)E[X]>=E[X^2] and S(p)>=s+1+G>0 on c>=j.

# Conversely take p=(s-j*c,c,...,c) for any 1<=c<j.
# G <= (s+1)c/(c+j)-1 and J>=0. The bounded-width up matrix has
# at most j ones per row and per column, so F_j(s+1)<=j^2 F_j(s).
# The exact first moment (s+1)F_j(s)-F_j(s+1) then gives
# s-j^2 <= E[X] <= s for s>=j^2. Use E[X^2]>=E[X]^2.
Gmax_thin = (s+1)*(j-1)/(2*j-1)-1
upper_thin = s+1-(s-j*j)**2+(1+2*s)*Gmax_thin
print("Thin-endpoint S(p)<0 for every 1<=c<j, j>=2, s>=4*j^3:",
      shifted_certificate(-upper_thin,4*j**3))

def dim(p):
    z = [a+len(p)-1-i for i,a in enumerate(p)]
    num = factorial(sum(p))*prod(a-b for i,a in enumerate(z) for b in z[i+1:])
    den = prod(factorial(a) for a in z)
    d,rem = divmod(num,den)
    assert not rem
    return d

def grow(row, cap):
    out = defaultdict(int)
    for p,f in row.items():
        if len(p)<cap:
            out[p+(1,)]+=f
        for i,a in enumerate(p):
            if not i or p[i-1]>a:
                out[p[:i]+(a+1,)+p[i+1:]]+=f
    return out

def moments(row,j):
    L=q=Y=0
    for p,f in row.items():
        if len(p)==j:
            y=dim(p+(1,))-f
            L+=f*f
            q+=f*y
            Y+=y*y
    return L,q,Y

def score(p,m):
    L,q,Y=m
    n=sum(p)
    f=dim(p)
    g=dim(p+(1,))-f
    J=n*dim(p[:-1])-f if p[-1]==1 else 0
    return f*((n+1)*L-Y)+g*(L+2*q)-J*(L+q), f*L

row={():1}
counts=defaultdict(Counter)
first={}
for n in range(1,33):
    row=grow(row,32)
    assert sum(x*x for x in row.values())==factorial(n)
    mm={w:moments(row,w) for w in range(2,n)}
    for p in row:
        w=len(p)-1
        if w<2:
            continue
        a,b=score(p,mm[w])
        label="c>=k-1" if p[-1]>=w else "c<k-1"
        counts[label][(a>0)-(a<0)]+=1
        if a<0:
            first.setdefault(label,(n,p,Fraction(a,b)))
        if p[-1]>=w:
            assert a>0
print("All upper endpoints, 3<=k<=s<=32; (negative,zero,positive):")
for label,ctr in counts.items():
    print(label,tuple(ctr[i] for i in (-1,0,1)),"first negative",first.get(label))

# k=4, c=2: this is an interior endpoint (J=0), so merging all interior
# shapes cannot be justified by pointwise positivity as it can at k=3.
row={():1}
firstneg=None
for n in range(1,109):
    row=grow(row,3)
    if n<8:
        continue
    a,b=score((n-6,2,2,2),moments(row,3))
    if a<0 and firstneg is None:
        firstneg=(n,(n-6,2,2,2),a,b)
    if n==108:
        print("At k=4,s=108,c=2: floor(1000*S(p)) =",1000*a//b,
              "rigorous upper bound =",upper_thin.subs({s:108,j:3}))
print("First negative on k=4, c=2 hook-ended family: (s,p,numerator,denominator)",
      firstneg)
```
