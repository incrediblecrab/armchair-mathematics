```python
from fractions import Fraction as F
from math import gcd

p = 11
N = p**6
rows = [(120,40,10,28,16,-677600,-8360),
        (156,52,13,40,16,-1258400,-11660),
        (520,130,78,90,12,-16988400,-36960)]
bad = (2,3,5,7,13)

def two(x,z,B,H):
    return (x*x-B*H*z*z)**2, 4*x*z*(x-B*z)*(x-H*z)

def three(x,z,B,H):
    a,b = -B-H,B*H
    d = 3*x**4+4*a*x**3*z+6*b*x*x*z*z-b*b*z**4
    v = x**6+2*a*x**5*z+5*b*x**4*z*z-5*b*b*x*x*z**4-2*a*b*b*x*z**5-b**3*z**6
    return x*d*d-8*x*(x-B*z)*(x-H*z)*v, z*d*d

def scale(x,z,B,H,m,mod=None):
    for f in ([two]*4 if m==16 else [two,two,three]):
        x,z = f(x,z,B,H)
        if mod:
            x%=mod; z%=mod
    return x,z

def logunit(x,k):
    n=p**k
    d=(pow(x,p-1,n)-1)%n
    assert d%p==0 and k<=6
    return sum((-1)**(j-1)*pow(d,j,n)*pow(j*(p-1),-1,n)
               for j in range(1,k))%n

def lw(row,X,Z):
    K,C,B,H,m,f2,d1=row
    x,z=scale(X,Z,B,H,m,N)
    assert x%p
    s=z*pow(x,-1,N)%N
    assert s%(p*p)==0
    # F_11(1,s)=1+f2*s² mod p^6. In z([11]P) mod p^6,
    # omitting O(s²) in the reversed psi_11 costs at least p^7.
    f=(1+f2*s*s)%N
    ss=s*(p+d1*s)**2*pow(f,-1,N)%N
    assert ss%p**4==0 and logunit(f,5)%p**3==0
    inv=pow(m*m,-1,p*p)
    L=(logunit(x,3)//p + logunit(f,5)//p**3)*inv%(p*p)
    W=(ss//p**4)*inv%(p*p)
    return L,W

def project(x,z,l):
    if z%l: return x*pow(z,-1,l)%l,1
    if x%l: return 1,0
    return None

def corrections(row,X,Z):
    K,C,B,H,*_=row
    x,z=scale(X,Z,B,H,12)
    g=gcd(x,z); x//=g; z//=g
    out=[]
    for l in bad:
        v=0
        while g%l==0: g//=l; v+=1
        out.append(F(v,144))
        P=project(x,z,l); seen=set()
        while P not in seen:
            assert P is not None
            seen.add(P)
            P=project(*two(*P,B,H),l)
    assert g==1
    return out

def h_and_w(row,X,Z):
    L,W=lw(row,X,Z)
    v=corrections(row,X,Z)
    h=L-sum(c.numerator*pow(c.denominator,-1,p*p)*(logunit(l,3)//p)
            for l,c in zip(bad,v))
    return h%(p*p),W

def add(P,Q,B,H):
    x,y=P; z,w=Q
    m=(3*x*x-2*(B+H)*x+B*H)/(2*y) if P==Q else (w-y)/(z-x)
    u=m*m+B+H-x-z
    return u,m*(x-u)-y

base=[]
for row in rows:
    K,C,B,H,*_=row
    P0=(F(C),F(K)); T=P0
    h0,w0=h_and_w(row,C,1)
    base.append((lw(row,C,1)[0],h0,w0))
    audit=[]
    for j in range(1,8):
        x,y=T
        assert y*y==x*(x-B)*(x-H)
        h,w=h_and_w(row,x.numerator,x.denominator)
        assert ((h-j*j*h0)%(p*p),(w-j*j*w0)%(p*p))==(0,0)
        audit.append((h,w))
        T=add(T,P0,B,H)
    print("B,H",B,H,"(global height/11, log squared/121) mod 121 at [1..7]P0",audit)

for name in ("constant","branch10"):
    keep_qc=[]; keep_both=[]
    for u in range(p*p):
        t=p*u if name=="constant" else (p*p*u*u-1)*pow(10,-1,N)%N
        eq=[]
        for j,row in enumerate(rows):
            K,C,*_=row
            L,W=lw(row,C+K*t,1)
            if j<2:
                L0,h0,w0=base[j]
                eq.append((L-L0-h0*(W*pow(w0,-1,p*p)-1))%(p*p))
        if eq[0]==eq[1]:
            keep_qc.append(u)
            if W%p==0:
                keep_both.append(u)
    print(name,"QC zeros mod 121:",keep_qc,"also passing factor (78,90) mod 11:",keep_both)
```
