```python
from fractions import Fraction as F
from math import gcd, lcm
from collections import Counter
import sympy as sp

# First diameter not ruled out by the terminal chord lemma. At d=11
# its two sign-change roots in beta-2 isolate 3 as the ONLY possible
# integral beta. Test beta=3 without bounding k OR the denominator of t.
d, beta, n = 11, 3, 9
A,B = [0,1],[1,0]
for v in (A,B):
    for _ in range(2,d):
        v.append(beta*v[-1]-v[-2])
drop=lambda v:n*n*v[n]-(2*n+1)*sum(v[:n])
T=F(-drop(B),drop(A))
U,V=A[5]+A[6],-B[5]-B[6]
assert (U,V)==(199,76) and U*T>V
assert A[-1]*T+B[-1]>0
# Bisect outwards to keep enumeration exhaustive, then apply the exact
# squared chord bound at every rational t. A hit has t<1: otherwise
# all gaps are >=1 while g_d <= sqrt(1+t)<=2 and they are increasing.
lo,hi=T,F(1)
for _ in range(60):
    mid=(lo+hi)/2
    if (A[-1]*mid+B[-1])**2 <= 1+mid: lo=mid
    else: hi=mid

# Write t=a/b in lowest terms, C=199a-76b>0. Turn 17 requires
# C | b²(a+b). But gcd(C,b)|199 and gcd(C,a+b)|275, hence
# C | 199²*275. This bounds a,b at fixed beta,d with NO search cap.
bound=U**2*(U+V)
print("T =",T,"; terminal upper bound <",hi+F(1,2**60),
      "; central divisor C divides",bound,"=",sp.factorint(bound))
def ceil(x): return -((-x.numerator)//x.denominator)

# Parametrize all intersections by the two integer variables D=k-theta1
# and c=c_d. The terminal quadratic row determines M=theta1-theta2.
# Evaluate at three points to recover each rational affine form.
def rows(a,b,D,c):
    G=[A[i]*a+B[i]*b for i in range(d)]
    g=[F(x,b) for x in G]
    S,H=sum(g),g[-1]
    t=g[1]
    J=1+H-(1-t)*S
    k=D*S-c*H
    M=t*D+(1+t)/(S-1)-c*H*J/(S*(S-1))
    yield "k",k
    yield "gap2",M
    x=F(0)
    for i in range(1,d):
        h,j=g[i-1:i+1]
        x+=h
        drift=k-D*x
        var=k+(M+(k-D+1)*(1+t)-2*k)*x+(D-M)*x*x
        yield "c"+str(i),(var-j*drift)/(h*(h+j))
        yield "b"+str(i),(var+h*drift)/(j*(h+j))

def restrict(lat,a,b,c):
    m=lcm(a.denominator,b.denominator,c.denominator)
    if m==1: return lat
    A,B,C=int(a*m),int(b*m),int(c*m)
    ox,oy,u,v,w=lat
    aa=(A*u)%m
    bb=(A*v+B*w)%m
    rhs=(-C-A*ox-B*oy)%m
    h=gcd(aa,m)
    j=gcd(bb,h)
    if rhs%j: return None
    ly=h//j
    y0=(rhs//j*pow(bb//j,-1,ly))%ly if ly>1 else 0
    lx=m//h
    inv=pow(aa//h,-1,lx) if lx>1 else 0
    x0=(rhs-bb*y0)//h*inv%lx
    step=-(bb*ly//h)*inv%lx
    ox,oy=ox+u*x0+v*y0,oy+w*y0
    u,v,w=u*lx,(u*step+v*ly)%(u*lx),w*ly
    return (ox-(oy//w)*v)%u,oy%w,u,v,w

counts=Counter()
records=[]
for C in sp.divisors(bound):
    C=int(C)
    low=ceil(C/(U*hi-V))
    high=ceil(C/(U*T-V))-1
    residue=(-C*pow(V,-1,U))%U
    for b in range(low+(residue-low)%U,high+1,U):
        a=(V*b+C)//U
        if gcd(a,b)!=1: continue
        H=A[-1]*a+B[-1]*b
        if H*H>b*(a+b): continue
        counts["strict drop and chord"]+=1
        Y=sum(A)*a+sum(B)*b
        J=b*b+b*H-(b-a)*Y
        assert Y==b+55*C and H==34*C-a and J==C*(55*a-21*b)
        if (Y*b*(a+b))%gcd(H*J,Y*(Y-b)): continue
        counts["terminal Diophantine equation"]+=1
        lat=(0,0,1,0,1)
        for (tag,f),(_,g),(_,h) in zip(rows(a,b,0,0),rows(a,b,1,0),rows(a,b,0,1)):
            lat=restrict(lat,g-f,h-f,f)
            if lat is None:
                counts["incompatible at "+tag]+=1
                break
        if lat is not None:
            counts["all affine integrality"]+=1
            if len(records)<5:
                records.append((C,a,b,lat[2].bit_length(),lat[4].bit_length()))
print("d=11, integral beta, arbitrary valency: counts",dict(counts))
print("first congruence survivors (C,a,b,lattice diagonal bit lengths):",records)
print("An affine integrality survivor is NOT a realized graph.")
```
