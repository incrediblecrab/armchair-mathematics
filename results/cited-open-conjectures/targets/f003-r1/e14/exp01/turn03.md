```python
from itertools import product
from collections import Counter
from math import gcd

# Use the ATLAS maximal-subgroup classification of J4 as structural input:
# the maximal subgroups whose orders are divisible by 11^2 are of types
# Y = 11^(1+2):(5 x 2.S4) and U = PSU3(11):2. No fusion labels are input.
# C_G(y) lies in one of these for |y|=11: C_P(y) has order at least 121.
p = 11
I = (1,0,0,1)
def mul(A,B):
    a,b,c,d=A; e,f,g,h=B
    return ((a*e+b*g)%p,(a*f+b*h)%p,(c*e+d*g)%p,(c*f+d*h)%p)
def det(A): return (A[0]*A[3]-A[1]*A[2])%p
def inv(A):
    a,b,c,d=A
    return tuple(x*pow(det(A),-1,p)%p for x in (d,-b,-c,a))
def act(A,v):
    a,b,c,d=A; x,y=v
    return ((a*x+b*y)%p,(c*x+d*y)%p)
def generated(gens):
    S={I}; todo=[I]
    while todo:
        A=todo.pop()
        for B in gens:
            T=mul(A,B)
            if T not in S: S.add(T); todo.append(T)
    return S
def order(A):
    B=A; n=1
    while B!=I: B=mul(B,A); n+=1
    return n

Q=generated([(0,1,10,0),(1,3,3,10)])
K={A for A in product(range(p),repeat=4) if det(A)
   and all(mul(mul(A,B),inv(A)) in Q for B in Q)}
assert len(K)==240

# Every order-11 element of U is unipotent and fixes a unique isotropic
# line: for a regular Jordan block the fixed space is a line, and for
# type (2,1) it is the tangent plane at the isotropic image of (y-1).
# Thus its entire centralizer lies in the semilinear point stabilizer.
# In SU3 the torus diag(d,d^(p-1),d^(-p)) acts on the (2,3) coordinate
# of the Heisenberg radical by d^(2p-1). The field involution conjugates
# F_121. These are matrices on a=x+iy (i^2=-1); the determinant gives
# the action on the central coordinate. Quotienting SU3 by scalars is
# harmless: a unipotent cannot be similar to a nontrivial scalar multiple.
def fm(u,v):
    x,y=u; a,b=v
    return ((x*a-y*b)%p,(x*b+y*a)%p)
def fpow(u,n):
    r=(1,0)
    while n:
        if n&1: r=fm(r,u)
        u=fm(u,u); n//=2
    return r
vectors=list(product(range(p),repeat=2))
nz=set(vectors)-{(0,0)}
torus=set()
for d in nz:
    a,b=fpow(d,2*p-1)
    torus.add((a,-b%p,b,a))
F=(1,0,0,p-1)
B=torus|{mul(A,F) for A in torus}
assert len(B)==2*(p*p-1)//gcd(3,p+1)==80

def bounds(L):
    central=p**3*sum(det(A)==1 for A in L)
    # P-conjugation runs through all p central coordinates at fixed v!=0.
    # Each complement element fixing v therefore has exactly p^2 lifts
    # centralizing the specified (v,z).
    regular=Counter(p*p*sum(act(A,v)==v for A in L) for v in nz)
    return central,regular
yc,yr=bounds(K); uc,ur=bounds(B)
print("Local |C(y)| at central-type y; |C(y)|:number of noncentral vectors")
print("Y:",yc,sorted(yr.items()))
print("U:",uc,sorted(ur.items()))
assert yc==31944 and set(yr)=={242}
assert uc==10648 and max(ur)==242

# Recheck the no-fusion diagonal obstruction from turn 2. Its consequence
# is that 'central' versus 'noncentral' agrees across *all* Sylows of J4
# containing y, including the Sylows in either type of maximal subgroup.
D=(2,0,0,pow(2,-1,p))
assert D in generated([(1,1,0,1),(1,0,1,1)])
assert not any(A[2]==0 and (A[0],det(A))==(D[0],D[3]) for A in K)
assert len({act(A,(1,0)) for A in K})==120
assert len({det(A) for A in K})==10
for tag,lower,upper in [('central',yc,max(yc,uc)),
                        ('noncentral',min(yr),max(max(yr),max(ur)))]:
    assert lower==upper
    print(tag,"|C_J4(y)| lower = upper =",lower,"so C_J4(y)=C_Y(y)")

# Fix the order-11 part y and classify the commuting nonidentity
# 2-elements w up to C_G(y), since s=yw. The normal 11-subgroup of
# C_Y(y) is P for central y, or <v,Z(P)> for noncentral y=(v,0).
# Sylow conjugacy puts w in the displayed complement. Complement
# classes cannot fuse in the semidirect product, by projection.
v=(1,0)
rows=[]
for tag,L in [('central',{A for A in K if det(A)==1}),
              ('noncentral',{A for A in K if act(A,v)==v})]:
    remaining={A for A in L if order(A)>1 and order(A)&(order(A)-1)==0}
    while remaining:
        w=min(remaining)
        orb={mul(mul(A,w),inv(A)) for A in L}
        remaining-=orb
        allowed=vectors if tag=='central' else [(x,0) for x in range(p)]
        fixed=sum(act(w,x)==x for x in allowed)*(p if det(w)==1 else 1)
        cen=fixed*(len(L)//len(orb))
        n=11*order(w)
        b=n//11
        rows.append((n,tag,cen,b))
rows.sort()
assert rows==[(22,'central',264,2),(22,'noncentral',22,2),(44,'central',44,4)]
print("Complete J4 {2,11}-ledger (ambient order, 11-part, ambient |C(s)|,"
      " exponent, exact previously computed local k, ambient k lower bound):")
local={(22,264):1089,(22,22):13189,(44,44):6534}
for n,tag,cen,b in rows:
    k=local[n,cen]
    print(n,tag,cen,b,k,">=",k)
print("Distinct certified local classes / ambient classes:",len(rows),"/",len(rows))
```
