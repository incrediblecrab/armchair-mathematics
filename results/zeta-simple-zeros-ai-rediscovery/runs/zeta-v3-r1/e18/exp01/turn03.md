```python
from fractions import Fraction as F
from math import factorial, isqrt

# Outward-rounded real rectangles, in units of 2^-86.
D = 1 << 86
def enc(x):
    x = F(x)*D
    return (x.numerator//x.denominator, -((-x.numerator)//x.denominator))
def add(x,y): return (x[0]+y[0],x[1]+y[1])
def neg(x): return (-x[1],-x[0])
def mul(x,y):
    p = [a*b for a in x for b in y]
    return (min(p)//D,-((-max(p))//D))
def inv(x):
    assert x[0]*x[1]>0
    return (D*D//x[1],-((-D*D)//x[0]))
def sq(x):
    return (0 if x[0]<=0<=x[1] else min(a*a for a in x)//D,
            -((-max(a*a for a in x))//D))
O=enc(0)
def real(q): return (enc(q),O)
Z=real(0)
def ca(z,w): return (add(z[0],w[0]),add(z[1],w[1]))
def cn(z): return (neg(z[0]),neg(z[1]))
def cm(z,w):
    a,b=z; c,d=w
    return (add(mul(a,c),neg(mul(b,d))),add(mul(a,d),mul(b,c)))
def cr(z,r): return (mul(z[0],r),mul(z[1],r))
def norm2(z): return add(sq(z[0]),sq(z[1]))
def ci(z): return cr((z[0],neg(z[1])),inv(norm2(z)))
def times_i(z): return (neg(z[1]),z[0])
def cpow(z,k):
    w=real(1)
    while k:
        if k%2: w=cm(w,z)
        k//=2
        if k: z=cm(z,z)
    return w
def widen(z,e): return tuple((a-e,b+e) for a,b in z)

# log on [1,2] by the atanh series. The omitted tail is < 3*(1/3)^81.
def lgsmall(x):
    x=F(x)
    assert 1<=x<=2
    v=(x-1)/(x+1)
    a=enc(2*sum(v**(2*j+1)/(2*j+1) for j in range(40)))
    assert 3*D<3**81
    return (a[0],a[1]+1)
lg2=lgsmall(2)
N=32
P=18
terms={}
for n in range(1,N+1):
    j=n.bit_length()-1
    L=add(mul(enc(j),lg2),lgsmall(F(n,2**j)))
    assert L[1]<4*D
    u=(O,neg(L))
    p=[real(1)]
    for m in range(1,65):
        p.append(cr(cm(p[-1],u),enc(F(1,m))))
    # Taylor remainder for exp(-i*x) along a real segment.
    assert 4**65*D<factorial(65)
    v=Z
    for w in p: v=ca(v,w)
    phase=widen(v,1)
    root=isqrt(n*D*D)
    weight=inv((root,root+1))
    terms[n]=(phase,[cr(w,weight) for w in p[:P+1]])

# Euler--Maclaurin through B12 at N=32.
B=[F(1,6),-F(1,30),F(1,42),-F(1,30),F(5,66),-F(691,2730)]
def poly_at(k):
    coeff=[Z]*(P+1)
    for n in range(1,N+1):
        v,p=terms[n]
        vk=cpow(v,k)
        poly=[cm(vk,w) for w in p]
        if n<N: coeff=[ca(a,b) for a,b in zip(coeff,poly)]
    # poly now corresponds to N^(-s), s=1/2+i(k+h).
    s=(enc(F(1,2)),enc(k))
    invden=ci(ca(s,real(-1)))
    rat=[cr(invden,enc(N))]
    fac=cn(times_i(invden))
    for j in range(P): rat.append(cm(rat[-1],fac))
    rat[0]=ca(rat[0],real(F(1,2)))
    poch=[real(1)]
    for j in range(11):
        z=ca(s,real(j))
        poch=[ca(cm(w,z),v) for w,v in
              zip(poch+[Z],[Z]+[times_i(w) for w in poch])]
        m=j+1
        if m%2:
            b=enc(B[m//2]/(factorial(m+1)*N**m))
            for d,w in enumerate(poch): rat[d]=ca(rat[d],cr(w,b))
    for j in range(P+1):
        for d in range(j+1): coeff[j]=ca(coeff[j],cm(poly[d],rat[j-d]))
    return coeff,[cr(coeff[j],enc(j)) for j in range(1,P+1)]
jets={k:poly_at(k) for k in range(16,65)}

# In disks of radius 1/2 around evaluation points, 0<=Re s<=1 and
# |(s)_12|<=67^12. Sup |B12({x})|/12! <= 4/6^12 by its Fourier series.
REM=F(4*N,11)*F(67,6*N)**12
# On |h|<=2 about each integer center, |s+j|<70 (0<=j<=11),
# |s-1|>=14 and n^{-Re s}<=192. Bound the six correction terms
# inside the N^(-s) bracket by the infinite geometric majorant below.
q=F(70,6*N)
M=16384
assert 192*(N-1+F(N,14)+F(1,2)+F(4,6)*q/(1-q*q))<M
# Cauchy for the Taylor coefficients of the EM approximant; |h|<=1/2.
r=F(1,4)
EV=enc(REM+M*r**(P+1)/(1-r))[1]
ED=enc(2*REM+F(M,2)*r**P*(P+1-P*r)/(1-r)**2)[1]
U=4096
def value(l,r,d):
    k=(l+r+U)//(2*U)
    h=((l-k*U)*(D//U),(r-k*U)*(D//U))
    assert max(map(abs,h))<=D//2
    z=Z
    for w in reversed(jets[k][d]): z=ca(w,cr(z,h))
    return widen(z,[EV,ED][d])

# theta'=(Re psi(1/4+i*t/2)-log(pi))/2. In the digamma series
# each real summand is increasing in b=t/2. The absolute tail for
# n>=128 is bounded by sum(1/n^2+1024/n^3).
a=F(1,4)
def dig(b):
    return sum(F(1,n+1)-(n+a)/((n+a)**2+b*b) for n in range(128))
tail=F(1,127)+F(512,127**2)
assert -1+dig(8)-tail>0 and dig(32)+tail<5
# Since 0<gamma<1 and 1<log(pi)<2, |theta'|<2.
# At |Z|<=1/4 a stationary point would require |d zeta/dt|<1/2.
for L,R in [(16,32),(32,64)]:
    cells=[(l,l+U//2) for l in range(L*U,R*U,U//2)]
    certified=[0,0]
    unresolved=[]
    while cells:
        l,r=cells.pop()
        if norm2(value(l,r,0))[0]>D//16: certified[0]+=1
        elif norm2(value(l,r,1))[0]>D//4: certified[1]+=1
        elif r-l==1: unresolved.append((l,r))
        else:
            m=(l+r)//2
            cells.extend([(l,m),(m,r)])
    # Disjoint peak--dip--peak brackets with |Z(peak)|>1/4>|Z(dip)|.
    hi=lo=None
    triples=[]
    for j in range(16*L,16*R+1):
        v=norm2(value(j*(U//16),j*(U//16),0))
        if v[0]>D//16:
            if lo is not None: triples.append((hi,lo,j))
            hi,lo=j,None
        elif v[1]<D//16 and hi is not None and lo is None: lo=j
    print((L,R),"cells certified by value/derivative:", certified,
          "unresolved:",len(unresolved))
    print("brackets (units of 1/16):", triples)
    if not unresolved:
        # A component of {|Z|<1/4} containing a dip inside its bracket
        # has opposite endpoint levels by Rolle, since Z' never vanishes
        # on its closure. Its +1/4 endpoint is a regular interior crossing.
        print("R_(1/4) >=",len(triples),"C = 0, charging surplus >=",len(triples)-2)
```
