```python
from fractions import Fraction as F
from math import factorial
from sympy import Matrix

# Test every nonnegative profile supported on the two bands whose combined
# mass, divided by pi, is at most 14. This includes nonconstant profiles.
D = 2**180
def box(a,b): return F((a*D).__floor__(),D), F((b*D).__ceil__(),D)
def pt(x): return F(x),F(x)
def add(a,b): return box(a[0]+b[0],a[1]+b[1])
def sub(a,b): return box(a[0]-b[1],a[1]-b[0])
def mul(a,b):
    v=[s*t for s in a for t in b]
    return box(min(v),max(v))
def div(a,b):
    assert b[0]>0
    return mul(a,(1/b[1],1/b[0]))
def atan(t):
    z=sum((-1)**k*t**(2*k+1)/(2*k+1) for k in range(80))
    return box(z,z+t**161/161)
pi=sub(mul(pt(16),atan(F(1,5))),mul(pt(4),atan(F(1,239))))
def logred(y):
    assert 1<=y<=2
    t=(y-1)/(y+1)
    z=2*sum(t**(2*k+1)/(2*k+1) for k in range(64))
    return box(z,z+2*t**129/(129*(1-t*t)))
L=logred(F(2))
def logpos(y):
    assert y>=1
    k=0
    while y>=2: y/=2; k+=1
    return add(mul(pt(k),L),logred(y))
assert 20*L[1]<14

bern=[F(1,6),F(-1,30),F(1,42),F(-1,30),F(5,66),
      F(-691,2730),F(7,6),F(-3617,510)]
H=[]
for j,B in enumerate(bern,1):
    n=2*j
    z=box(*(abs(B)*(2*p)**n/(2*factorial(n)) for p in pi))
    y=div(pt(F(4*n*n,n-1)),z)
    H.append((logpos(y[0])[0],logpos(y[1])[1]))

# Uncorrected Pick matrix A. Construct rational R=S/scale with
# A >= R + 10^-11 I by an entrywise enclosure and the row-sum bound.
scale=10**40
def lower_entry(i,j):
    lo,hi=div(add(H[i],H[j]),pt(2*i+2*j+3))
    n=(lo*scale).__floor__()
    assert n<=lo*scale<=hi*scale<=n+2
    return n-(scale//10**11+16 if i==j else 0)
S=Matrix(8,8,lower_entry)
assert S==S.T and all(S[:k,:k].det()>0 for k in range(1,9))
det=int(S.det())
adj=S.inv()*det
assert all(v.is_Integer for v in adj)

# K_ij(t)=(x_i*x_j+t^2)/((x_i^2+t^2)(x_j^2+t^2)).
# K is the Gram matrix of the two columns x_i/(x_i^2+t^2), t/(x_i^2+t^2).
# Thus K <= tr(R^-1 K) R. Bound this trace for an entire interval at once.
u=[4*j-1 for j in range(1,9)]   # x_j=u_j/2
def prod(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return c
def multiply_all(factors):
    p=[1]
    for f in factors: p=prod(p,f)
    return p
def trace_bound(l,h):
    # y=4t^2=(l+h*z)/(1+z), 0<=z<=infinity. Bound numerator
    # coefficientwise by a rational multiple of the positive denominator.
    ds=[[b*b+l,b*b+h] for b in u]
    den=multiply_all(ds)
    omit=[multiply_all(ds[:i]+ds[i+1:]) for i in range(8)]
    numer=[0]*17
    for i in range(8):
        for j in range(i+1):
            p=prod(prod(omit[i],omit[j]),
                   prod([u[i]*u[j]+l,u[i]*u[j]+h],[1,1]))
            w=4*scale*int(adj[i,j])*(1 if i==j else 2)
            for k,a in enumerate(p): numer[k]+=w*a
    return max(F(a,det*b) for a,b in zip(numer,prod(den,den)))
m=trace_bound(784,900)
print("Uniform upper bound for tr(R^-1 K), rounded UP to millionths:",
      (m*10**6).__ceil__())
print("Uniform upper bound for 14 tr(R^-1 K), rounded UP to millionths:",
      (14*m*10**6).__ceil__())
assert 14*m<1

# At s=3/2 +/- (29/2)i, |zeta(s)|>=1/zeta(3/2)>=1/3,
# |s-1|>14, |s|^2=425/2. Thus |B(s)|>1/256.
assert F(14,1)/(4*F(425,2)*3)>F(1,256)
# The half-plane Poisson kernel there is >=4/(5*pi) on the matching band.
# Jensen/Fatou for the bounded analytic B bounds the normalized mass of
# a valid minorant on the two bands together by (5/2)*log 256=20 log 2<14.
# Hence A - integral(g K)/pi >= 10^-11 I for every such profile.
```
