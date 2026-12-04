```python
from fractions import Fraction as F
from math import gcd, isqrt
from sympy import factorint

# Is the coefficient-box sieve missing odd-index cosets? Certify saturation
# using a fundamental parallelepiped and an exhaustive naive-height search.
# Heights below use log base 2; lambda = lim 4^-n h(x(2^n P)).
def add(P,Q,A,B):
    if P is None: return Q
    if Q is None: return P
    x,y=P
    z,w=Q
    if x==z and y==-w: return None
    t=(3*x*x+2*(B-A)*x-A*B)/(2*y) if x==z else (w-y)/(z-x)
    h=t*t-(B-A)-x-z
    return h,t*(x-h)-y

def neg(P):
    return None if P is None else (P[0],-P[1])

def ceil_log2(n):
    return (n-1).bit_length()

def constants(A,B):
    # Duplication forms f=(X^2+AB Z^2)^2, g=4XZ(X-AZ)(X+BZ).
    # If p divides Z then f is a unit. Otherwise dehomogenize at Z=1.
    # A common zero mod p implies p | 2AB(A+B).
    exps={}
    for p in map(int,factorint(2*A*B*(A+B))):
        roots=[0]
        mod=1
        e=0
        while roots:
            nxt=mod*p
            roots=[x for r in roots for x in range(r,nxt,mod)
                   if (x*x+A*B)**2 % nxt==0 and 4*x*(x-A)*(x+B)%nxt==0]
            mod=nxt
            if roots: e+=1
        exps[p]=e
    D=1
    for p,e in exps.items(): D*=p**e
    C=max((1+A*B)**2,4*(1+A)*(1+B))
    # H^4 <= max(|f|,|g|) <= C H^4, gcd(f,g) divides D.
    return C,D,exps

def h_interval(P,A,B,C,D,n=5):
    x,z=(1,0) if P is None else P[0].as_integer_ratio()
    for _ in range(n):
        f=(x*x+A*B*z*z)**2
        g=4*x*z*(x-A*z)*(x+B*z)
        k=gcd(f,g)
        x,z=f//k,g//k
    H=max(abs(x),abs(z))
    return (F(3*(H.bit_length()-1)-ceil_log2(D),3*4**n),
            F(3*ceil_log2(H)+ceil_log2(C),3*4**n))

def small_x(A,B,H):
    # Reduced x=i/j^2; its signed squarefree numerator part divides AB.
    divs=[1]
    for p in map(int,factorint(A*B)):
        divs += [p*k for k in divs]
    ns=[k*r*r for k in divs for r in range(1,isqrt(H//k)+1)]
    yield F(0)
    for j in range(1,isqrt(H)+1):
        a,b=A*j*j,B*j*j
        for n in ns:
            if gcd(j,n)!=1: continue
            for i in (n,-n):
                w=i*(i-a)*(i+b)
                if w>=0 and isqrt(w)**2==w:
                    yield F(i,j*j)

for A,B,basis in [
    (1,2808,[(F(69277,1156),F(125082945,39304))]),
    (2,2754,[(F(-16),F(888)),(F(-51),F(2703))])
]:
    C,D,exps=constants(A,B)
    ht=lambda P: h_interval(P,A,B,C,D)
    print("curve",(A,B),"duplication C,D",C,D,"max gcd valuations",exps,flush=True)
    corners=basis if len(basis)==1 else [add(basis[0],S,A,B)
                                         for S in (basis[1],neg(basis[1]))]
    for label,P in list(zip(("R1","R2"),basis))+[
        ("corner"+str(j),P) for j,P in enumerate(corners)
    ]+[("P0(d="+str(d)+")",(F(54*d),F(54*d*e)))
       for d,e in ([(1,53)] if A==1 else [(1,52),(2,53)])]:
        print(label,"canonical height interval",tuple(map(str,ht(P))))
    # Every coset has a representative in [-1/2,1/2]^rank modulo torsion.
    # The maximum of the positive quadratic form on that box is reached
    # at a vertex. Thus h(rep) <= max lambda(corner)/4 + log2(D)/3.
    bound=max(ht(P)[1] for P in corners)/4+F(ceil_log2(D),3)
    H=1<<(-(-bound.numerator//bound.denominator))
    print("all cosets represented at naive x-height <=",H,flush=True)
    tor=[None,(F(0),F(0)),(F(A),F(0)),(F(-B),F(0))]
    if A==1:
        T=F(54),F(2862)
        tor += [add(T,P,A,B) for P in tor]
    grid=[((),None)]
    for R in basis:
        mult=[None]
        for _ in range(8):
            mult.append(add(mult[-1],R,A,B))
        grid=[(k+(i,),add(P,mult[i] if i>=0 else neg(mult[-i]),A,B))
              for k,P in grid for i in range(-8,9)]
    lookup={}
    for k,P in grid:
        for j,T in enumerate(tor):
            Q=add(P,T,A,B)
            if Q is not None:
                lookup.setdefault(Q[0],(k,j))
    small=sorted(set(small_x(A,B,H)))
    missing=[str(x) for x in small if x not in lookup]
    print("distinct affine x at or below bound",len(small),
          "not accounted for by basis + torsion",missing,flush=True)
    if not missing:
        print("SATURATED: every rational point belongs to the subgroup;",
              "largest abs coefficient used in lookup certificates",
              max(abs(i) for x in small for i in lookup[x][0]),flush=True)
```
