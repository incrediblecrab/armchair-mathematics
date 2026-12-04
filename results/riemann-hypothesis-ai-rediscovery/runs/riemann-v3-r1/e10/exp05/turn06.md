```python
from fractions import Fraction as F
from math import factorial, isqrt

D = 2**180
def box(a,b): return F((a*D).__floor__(),D), F((b*D).__ceil__(),D)
def pt(a): return F(a),F(a)
def add(a,b): return box(a[0]+b[0],a[1]+b[1])
def sub(a,b): return box(a[0]-b[1],a[1]-b[0])
def mul(a,b):
    v=[x*y for x in a for y in b]
    return box(min(v),max(v))
def div(a,b):
    assert b[0]>0
    return mul(a,(1/b[1],1/b[0]))
def logred(y):
    assert 1<=y<=2
    t=(y-1)/(y+1)
    z=2*sum(t**(2*k+1)/(2*k+1) for k in range(64))
    return box(z,z+2*t**129/(129*(1-t*t)))
L=logred(F(2))
def logpos(y):
    y=F(y)
    assert y>=1
    k=0
    while y>=2: y/=2; k+=1
    return add(mul(pt(k),L),logred(y))
def atan(t):
    assert 0<=t<=F(1,5)
    z=sum((-1)**k*t**(2*k+1)/(2*k+1) for k in range(80))
    return box(z,z+t**161/161)
pi=sub(mul(pt(16),atan(F(1,5))),mul(pt(4),atan(F(1,239))))

# Bound the largest admissible constant minorant by evaluating at t=15.
# Complex intervals are pairs of real intervals.
def cmul(a,b):
    return (sub(mul(a[0],b[0]),mul(a[1],b[1])),
            add(mul(a[0],b[1]),mul(a[1],b[0])))
def cadd(a,b): return add(a[0],b[0]),add(a[1],b[1])
def trig(t,d):  # cos (d=0), sin (d=1); first omitted term positive
    assert 0<=t<=1
    z=sum((-1)**k*t**(2*k+d)/factorial(2*k+d) for k in range(16))
    return box(z,z+t**(32+d)/factorial(32+d))
def term(n):
    lo,hi=mul(pt(F(15,64)),logpos(n))
    w=((trig(hi,0)[0],trig(lo,0)[1]),(-trig(hi,1)[1],-trig(lo,1)[0]))
    for _ in range(6): w=cmul(w,w)
    r=isqrt(D**2//n)
    scale=(F(r,D),F(r+1,D))
    return mul(w[0],scale),mul(w[1],scale)

Z=(pt(0),pt(0))
for n in range(1,16): Z=cadd(Z,term(n))
den=F(1,4)+225
coef=(pt(-8/den+F(1,2)+F(1,384)),pt(-240/den+F(15,192)))
Z=cadd(Z,cmul(term(16),coef))
# Euler--Maclaurin at 16: |remainder| <= (16*17/2)*(1/6)*(2/3)/64.
err=F(17,72)
zIm=add(Z[1],(-err,err))
print("10^6 * Im zeta(1/2+15i) enclosed by",
      (zIm[0]*10**6).__floor__(),(zIm[1]*10**6).__ceil__())
assert zIm[0]>F(1,4) or zIm[1]<-F(1,4)
# Hence |B(1/2+15i)| > 1/256 and every valid band constant c is < 8 log 2.

bern=[F(1,6),F(-1,30),F(1,42),F(-1,30),F(5,66),
      F(-691,2730),F(7,6),F(-3617,510)]
H,Q=[],[]
for j,B in enumerate(bern,1):
    n=2*j
    z=box(*(abs(B)*(2*p)**n/(2*factorial(n)) for p in pi))
    y=div(pt(F(4*n*n,n-1)),z)
    H.append((logpos(y[0])[0],logpos(y[1])[1]))
    x=F(n)-F(1,2)
    Q.append(div(mul(pt(2),atan(x/(x*x+210))),pi))
def pivots(c,delta=0):
    h=[sub(a,mul(c,b)) for a,b in zip(H,Q)]
    A=[[div(add(h[i],h[j]),pt(2*i+2*j+3)) for j in range(8)] for i in range(8)]
    piv=[]
    for i in range(8): A[i][i]=sub(A[i][i],pt(delta))
    for k in range(8):
        d=A[k][k]; piv.append(d)
        if d[0]<=0:
            assert d[1]<0, "increase precision"
            break
        for i in range(k+1,8):
            for j in range(i,8):
                A[j][i]=A[i][j]=sub(A[i][j],div(mul(A[i][k],A[j][k]),d))
    return piv

p=pivots(mul(pt(8),L),F(1,10**10))
print("at c=log 256, pivots of A(c)-10^-10 I in units of 10^-15:",
      [((a*10**15).__floor__(),(b*10**15).__ceil__()) for a,b in p])
assert len(p)==8 and all(a>0 for a,b in p)

# Bracket the transition in the same one-parameter family, including invalid c.
def positive(m):
    p=pivots(pt(F(m,10**6)))
    return len(p)==8 and all(a>0 for a,b in p)
lo,hi=0,10**6
while positive(hi): lo,hi=hi,2*hi
while hi-lo>1:
    mid=(hi+lo)//2
    if positive(mid): lo=mid
    else: hi=mid
print("critical band amplitude lies between",F(lo,10**6),"and",F(hi,10**6))
```
