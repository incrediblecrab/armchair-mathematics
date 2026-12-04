```python
from fractions import Fraction as Q
from math import factorial, isqrt, prod
from functools import lru_cache
from sympy import bernoulli

# Certify the degree-8 candidate on r=1999/2000 by enclosing the whole
# circle, not just the samples. All numerical bounds below use integers.
D, K = 1 << 120, 1 << 20
def up(a,b): return -((-a)//b)
def iv(x):
    x=Q(x)
    return (D*x.numerator//x.denominator,up(D*x.numerator,x.denominator))
Z,O=iv(0),iv(1)
def add(a,b): return (a[0]+b[0],a[1]+b[1])
def sub(a,b): return (a[0]-b[1],a[1]-b[0])
def mul(a,b):
    if a==Z or b==Z: return Z
    v=(a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1])
    return (min(v)//D,up(max(v),D))
def scale(a,x):
    x=Q(x)
    l,h=sorted((a[0]*x.numerator,a[1]*x.numerator))
    return (l//x.denominator,up(h,x.denominator))
def ci(x,y=0): return (iv(x),iv(y))
def ca(a,b): return (add(a[0],b[0]),add(a[1],b[1]))
def cs(a,b): return (sub(a[0],b[0]),sub(a[1],b[1]))
def cm(a,b):
    return (sub(mul(a[0],b[0]),mul(a[1],b[1])),
            add(mul(a[0],b[1]),mul(a[1],b[0])))
def sc(a,x): return (scale(a[0],x),scale(a[1],x))
def widen(a,e):
    return tuple((l-e,h+e) for l,h in a)
def mag(a):
    s=sum(max(abs(l),abs(h))**2 for l,h in a)
    return Q(isqrt(s)+1,D)
zero,one=ci(0),ci(1)

# Precompute n^{-2^j/K} and n^{-i*2^j/K} via enclosed logs, Taylor
# at zero, and integer powers. Tables use hexadecimal digits for speed.
def logsmall(x):
    v=(x-1)/(x+1)
    S=sum(2*v**(2*j+1)/(2*j+1) for j in range(48))
    return (iv(S)[0],iv(S+2*v**97/(97*(1-v*v)))[1])
ln2=logsmall(Q(2))
def table(x):
    val=one
    for j in range(6,0,-1):
        val=ca(one,sc(cm(x,val),Q(1,j)))
    # |x| < 2^-17; exponential remainder < 2 |x|^7 < 2^-110.
    base=widen(val,D>>110)
    rows=[]
    for j in range(7):
        row=[one]
        for k in range(15): row.append(cm(row[-1],base))
        rows.append(row)
        for k in range(4): base=cm(base,base)
    return rows
L,p=64,10
tabs={}
for n in range(2,L+1):
    j=n.bit_length()-1
    v=scale(add(scale(ln2,j),logsmall(Q(n,1<<j))),Q(-1,K))
    tabs[n]=(table((v,Z)),table((Z,v)))
def lookup(n,ds,dt):
    t=one
    for j,k in ds: t=cm(t,tabs[n][0][j][k])
    for j,k in dt: t=cm(t,tabs[n][1][j][k])
    # Each coordinate of s was rounded down by <1/K. On Re(s)>=0,
    # |d(n^-s)/ds| <= log n < 5 on the connecting segment.
    return widen(t,up(10*D,K))
def digits(x):
    assert 0<=x<16**7
    return [(j,(x>>(4*j))&15) for j in range(7) if (x>>(4*j))&15]

r=Q(1999,2000)
qs=[Q(1)]+[Q(n,100000) for n in (23895,0,0,0,-52590,-8574,0,12941)]
assert sum(map(abs,qs[1:]))==Q(98,100)
qbox=list(map(ci,qs))
bc={}
for j in range(1,2*p):
    b=bernoulli(j+1)
    bc[j]=ci(Q(int(b.p),int(b.q)*factorial(j+1)))
# Euler-Maclaurin periodic Bernoulli bound: 4/(6^(2p)).
rem=Q(4*prod(130+j for j in range(2*p)),6**(2*p)*(2*p-1)*L**(2*p-1))
@lru_cache(None)
def H(y):
    if y<0:
        u,v=H(-y)
        return (u,(-v[1],-v[0]))
    # w=r(y+i)/(y-i), s=(y-i)/((1-r)y-i(1+r)).
    w=ci(r*(y*y-1)/(y*y+1),2*r*y/(y*y+1))
    den=((1-r)*y)**2+(1+r)**2
    sig=((1-r)*y*y+1+r)/den
    tau=2*r*y/den
    assert sig>0 and sig*sig+tau*tau<130**2
    s=ci(sig,tau)
    ds,dt=digits(int(sig*K)),digits(int(tau*K))
    A=one
    for n in range(2,L): A=ca(A,lookup(n,ds,dt))
    V=lookup(L,ds,dt)
    corr=zero
    for j in range(2*p-1,0,-1):
        corr=sc(cm(ca(s,ci(j-1)),ca(bc[j],corr)),Q(1,L))
    d=(sig-1)**2+tau**2
    corr=ca(corr,ci(Q(1,2)+L*(sig-1)/d,-L*tau/d))
    zeta=widen(ca(A,cm(V,corr)),iv(rem)[1])
    q=zero
    for a in reversed(qbox): q=ca(a,cm(w,q))
    return cs(cm(cm(q,w),zeta),one)

# For |z-y|<=delta (real y), |s(z)-s(y)|<.251 for delta<=1/2,
# by the difference formula for the Mobius map. Since sig>=1/2 and
# |s(y)|/sig<=1/sqrt(1-r^2)<32, |s(z)|/Re s(z)<67.
assert 2*r*Q(1,2)/((1+r)*(1+r-(1-r)/2))<Q(251,1000)
assert 32**2*(1-r*r)>1
# |w(z)-w(y)| <= 2r*delta/(|y-i|*(|y-i|-delta)).
# Thus |w(z)|<=5/3 for delta=1/4 and <=11/10 for delta=1/2, y>=7/2.
# The floor integral gives |F|<=1+|w|*|s|/Re s, including the filled value.
for U,M in [(Q(5,3),8192),(Q(11,10),256)]:
    assert 1+(1+Q(98,100)*U**8)*(1+67*U)<M

def certify(a,b,stepden,delta,M):
    h=Q(1,stepden)
    vals=[H(Q(a)+j*h) for j in range(-1,(b-a)*stepden+2)]
    peak=max(map(mag,vals[1:-1]))
    dd=max(mag(ca(cs(x,sc(y,2)),z)) for x,y,z in zip(vals,vals[1:],vals[2:]))
    # Cubic interpolant on j-1,...,j+2 differs from linear interpolation on
    # j,j+1 by at most max|second difference|/8. The 4th-derivative error
    # is <= (9/16)*M*(h/delta)^4 by Cauchy and real Lagrange interpolation
    # (rotate the complex remainder to be real before using Rolle).
    bound=peak+dd/8+Q(9,16)*M*(h/delta)**4
    def million(x): return up(x.numerator*10**6,x.denominator)
    print("y range",a,b,"node max, second diff, whole-arc upper (millionths):",
          *map(million,[peak,dd,bound]),flush=True)
    return bound
lo=certify(0,4,80,Q(1,4),8192)
hi=certify(4,256,20,Q(1,2),256)

# Remaining arc y>=256: sig is increasing in y^2, sig(256)>8.
# |zeta-1| <= 2^-8 + integral_2^infty x^-8 dx < 1/64.
# For B=wQ, sup_disk |B'|<10; |w-1|<1/100 on this arc.
assert ((1-r)*256**2+1+r)>8*(((1-r)*256)**2+(1+r)**2)
assert 1-r+Q(2,256)<Q(1,100)
assert Q(1,256)+Q(1,7*128)<Q(1,64)
outside=abs(sum(qs)-1)+Q(10,100)+Q(2,64)
print("remaining arc upper:",outside,"certified sup |QF-1| < 1:",
      max(lo,hi,outside)<1)
```
