```python
from fractions import Fraction as F
from collections import Counter
from itertools import product
from math import gcd

Ru = 2**14 * 3**3 * 5**3 * 7 * 13 * 29
target = F(89, 325)

# ATLAS Ru maximal subgroup 5^(1+2):[2^5], the normalizer of
# a Sylow 5-subgroup S. It is also N_Ru(Z(S)): it normalizes
# Z(S), is maximal, and the simple group Ru does not normalize Z(S).
# Construct this local group to count roots with a prescribed 5-part.
# S is the exponent-5 Heisenberg group. Its faithful 2-complement
# on S/Z(S) is a Sylow 2 of GL2(5), hence conjugate to the
# monomial matrices. Coprime lifts of this complement through
# Inn(S) are conjugate, so use the natural determinant lift.
I = (1,0,0,1)
E = (0,0,0,I)
Q = {(a,0,0,b) for a,b in product(range(1,5),repeat=2)}
Q |= {(0,a,b,0) for a,b in product(range(1,5),repeat=2)}
def mm(A,B):
    a,b,c,d=A
    e,f,g,h=B
    return ((a*e+b*g)%5,(a*f+b*h)%5,(c*e+d*g)%5,(c*f+d*h)%5)
def times(g,h):
    x,y,z,A=g
    u,v,w,B=h
    a,b,c,d=A
    U,V=(a*u+b*v)%5,(c*u+d*v)%5
    return ((x+U)%5,(y+V)%5,
            (z+(a*d-b*c)*w+3*(x*V-y*U))%5,mm(A,B))
def power(g,n):
    h=E
    while n:
        if n&1:
            h=times(h,g)
        g=times(g,g)
        n//=2
    return h
Zgen = {(0,0,z,I) for z in range(1,5)}
local = Counter()
for x,y,z in product(range(5),repeat=3):
    for A in Q:
        g=(x,y,z,A)
        # 32 kills the 2-part and acts invertibly on each C5.
        if power(g,32) in Zgen:
            n=next(n for n in (5,10,20,40,80,160) if power(g,n)==E)
            local[n]+=1
N=125*len(Q)
assert N==4000 and sum(local.values())<=N and Ru%N==0
mass={n:F(k,N) for n,k in local.items()}
print("Ru distinguished central Sylow line: |N|",N,
      "local counts",sorted(local.items()),
      "ambient masses",{n:str(mass[n]) for n in sorted(mass)})
# These are exact ambient masses with this prescribed *type* of
# 5-part, since the 5-part recovers a unique conjugate of Z(S).
# In particular the order-20 term alone is a lower bound for
# the ambient mass of order 20, with no fusion ambiguity.

def cert(label, terms):
    s=sum(terms,F(0))
    D=Ru*s
    assert D.denominator==1 and s>target
    print(label,"terms",list(map(str,terms)),"delta >=",s,
          "D >=",D,"325*Dmin-89*|Ru| =",325*D-89*Ru)

# Ru/(2^2 x Sz(8)):3: order 20 would lie in the index-three
# base, where no such order occurs. The cube of an element of
# order 24 would have order 8 in the base, also impossible.
# Ru order-24 mass is 1/12 (turn 9), order-29 mass is 2/29.
sz8=8**2*(8**2+1)*(8-1)
base_orders={a*b//gcd(a,b) for a in (1,2) for b in (1,2,4,5,7,13)}
assert not {8,20} & base_orders and (12*sz8)%29
cert("Ru / (2^2 x Sz(8)):3, index "+str(Ru//(12*sz8)),
     [mass[20],F(1,12),F(2,29)])

# Ru/L2(29): the tori have orders 14 and 15 and the unipotents
# have order 29. All 13-singular elements are additional misses.
spec={i for i in range(1,30) if any(n%i==0 for n in (14,15,29))}
assert not {13,20,24}&spec
cert("Ru / L2(29), index "+str(Ru//(29*(29**2-1)//2)),
     [mass[20],F(1,12),F(1,13)])

# This order-only exclusion covers the 2^(3+8):L3(2) maximal
# subgroup without any assumption about its action on the kernel.
cert("Ru / any H missing order 20 and primes 13,29",
     [mass[20],F(1,13),F(2,29)])
```
