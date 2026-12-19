```python
from fractions import Fraction as F
from math import gcd, isqrt

# Rank-one cover for I={0,1,2,51,53,54}, conjugating the second line.
# Changing the sign of s sends the original line product to minus its
# conjugate, interchanging twists 3 and 6 since -2 is a K-square.
# Thus choose twist 3. The reduced model and its x-map are
# E: y²=x(x²-631*D*x-199121), x=(901/2)*(7+D*s)/(s-5*D).
M=1549522252122998353200
def ka(z,w): return (z[0]+w[0],z[1]+w[1])
def km(z,w): return (z[0]*w[0]-2*z[1]*w[1],z[0]*w[1]+z[1]*w[0])
def fsqrt(z):
    if z<0: return None
    a,b=isqrt(z.numerator),isqrt(z.denominator)
    return F(a,b) if a*a==z.numerator and b*b==z.denominator else None
def ksqrroot(z):
    h=fsqrt(z[0]**2+2*z[1]**2)
    if h is None: return None
    a=fsqrt((h+z[0])/2)
    if a:
        r=(a,z[1]/(2*a))
        assert km(r,r)==z
        return r
    return None

X=(F(53,2),F(318))
AK=(0,-631); BK=(-199121,0)
Y=ksqrroot(km(X,ka(km(X,ka(X,AK)),BK)))
assert Y is not None
print("global base point at s=-1: x,y =",X,Y)

def ev(Z,d,m):
    r=F(Z[0])+F(Z[1])*d
    return r.numerator*pow(r.denominator,-1,m)%m

def plus(P,Q,A,B,m):
    if P is None: return Q
    if Q is None: return P
    x,y=P; z,w=Q
    if P==Q:
        lam=(3*x*x+2*A*x+B)*pow(2*y,-1,m)%m
    else:
        lam=(w-y)*pow(z-x,-1,m)%m
    xx=(lam*lam-A-x-z)%m
    return xx,(lam*(x-xx)-y)%m

def order(P,A,B,p):
    x,y=P
    if y==0: return 2
    R=P
    for i in range(1,2*p+5):
        if R==(x,-y%p): return i+1
        R=plus(R,P,A,B,p)
    raise AssertionError((p,P))

for p in (11,19,43):
    m=p*p
    og=order((-726%p,31350%p),2605,10404,p)
    o2=og//gcd(2,og)
    deep=M%(p*o2)==0
    print("\np",p,"ord(2G)",o2,"s²=1 mod p² forced:",deep)
    if not deep: continue
    Ds=[z for z in range(m) if (z*z+2)%m==0]
    assert len(Ds)==2 and pow(2,(p-1)//2,p)==p-1
    # At s=+1 the original line product has squareclass 6; multiplying
    # by 3 leaves class 2, nonsquare at either split completion.
    assert all(pow(3*(7+d)*(1+5*d)%p,(p-1)//2,p)==p-1 for d in Ds)
    dirs=[]
    for d in Ds:
        A=-631*d%m; B=-199121%m
        P=(ev(X,d,m),ev(Y,d,m))
        x,y=P
        assert (y*y-x*(x*x+A*x+B))%m==0
        if not y%p: break
        o=order((x%p,y%p),A,B,p)
        if o%p==0: break
        # The last addition [(o-1)]P + P lies in the formal group.
        # Its parameter -x/y equals the reciprocal chord slope mod p².
        R=P
        for j in range(1,o-1):
            R=plus(R,P,A,B,m)
        assert R[0]%p==x%p and R[1]%p==(-y)%p
        z=(x-R[0])*pow(y-R[1],-1,m)%m
        assert z%p==0
        a=(z//p)*pow(o,-1,p)%p
        # Derivative of the abelian logarithm along the s-disc.
        v=901*3*pow(4*y*(-1-5*d)**2,-1,p)%p
        dirs.append((a,v))
        print("  D mod p²",d,"P0 mod p²",P,"order",o,
              "formal parameter mod p²",z,"log(P0)/p mod p",a,
              "dx/ds /(2y) mod p",v)
    if len(dirs)==2:
        (a,v),(b,w)=dirs
        det=(a*w-b*v)%p
        print("  tangent determinant mod p",det)
        if a*b*det%p:
            print("  COMPLETE LOCAL CERTIFICATE: s=-1 is the only possible ratio.")
            # Rank <=1 makes both logarithms of any global P proportional
            # to those of P0. Since s=-1 mod p², opposite relative signs
            # give determinant/p² = +/-2*a*b != 0 mod p. Equal signs can
            # be made both positive by negation. For s != -1, subtract
            # P0: the determinant divided by p*(s+1) is then +/-det mod p.
            break
```
