```python
from fractions import Fraction as F
from collections import Counter

G = 2**10 * 3**3 * 5**2 * 7**3 * 17  # He
target = F(89, 325)

# ATLAS local inputs: a Sylow 7-subgroup S is extraspecial of
# exponent 7, with N(Z(S))=N(S)=S:(3 x S3), faithful on V=S/Z(S).
# A different line L has N(L)=(7:3 x L3(2)).2, L the first C7.
# We bound the entire 7-singular mass, including for He/Sp4(4).2,
# whose stabilizer contains 17 but not 7.
I = (1,0,0,1)
def mm(A,B):
    a,b,c,d=A
    e,f,g,h=B
    return ((a*e+b*g)%7,(a*f+b*h)%7,(c*e+d*g)%7,(c*f+d*h)%7)
def closure(gens):
    seen={I}
    todo=[I]
    while todo:
        A=todo.pop()
        for B in gens:
            C=mm(A,B)
            if C not in seen:
                seen.add(C)
                todo.append(C)
    return seen

# The S3 on V is its faithful 2-dimensional representation; the
# central C3 acts by scalars. Use the rotation eigenbasis.
R=(2,0,0,4)
T=(0,1,1,0)
Q=closure([R,T,(2,0,0,2)])
assert len(Q)==18
# Take the +1 eigenline of the reflection T and its inverse image E
# in S. E is elementary abelian of order 49. List the scalars
# induced by N(S) stabilizing E on E/Z(S).
scalars=Counter((a+b)%7 for a,b,c,d in Q if (a+b-c-d)%7==0)
print("He: stabilizer of E in N(S), scalars on E/Z with multiplicity in Q:",scalars)
assert set(scalars)=={1,2,4}

# Pick the unique T-fixed complement P of Z in E: T acts on Z
# by det(T)=-1 and on E/Z trivially. We show P is NOT central in
# a Sylow S'. Otherwise C_G(P) has unique Sylow S' (conjugate of
# the central-line case), so E <= S'. Both S and S' normalize E.
# Their images on E are the two transvection groups fixing Z and P.
# These generate SL2(7), which contains -I on E.
sl=closure([(1,1,0,1),(1,0,1,1)])
assert len(sl)==336 and (6,0,0,6) in sl
# In N_G(E) take the preimage U of the transvection group induced
# by S. A lift of -I normalizes U, and S is Sylow in U. By Sylow
# conjugacy we can adjust the lift by an element of U to normalize
# S. The adjustment acts trivially on E/Z, so the resulting scalar
# there is -1, contradicting the explicit stabilizer calculation.

# For a NONcentral line A, set a=|N(A):C(A)| and let b be the
# automizer order of a Sylow 7 in C(A)/A. This quotient has
# 7-part exactly 7. The ambient mass with 7-part generating a
# conjugate of A is (6/7a)(1-6/7b), by unique 7-part decomposition.
def mass(a,b):
    return F(6,7*a)*(1-F(6,7*b))

# For L, a=3 or 6. If a=3 then b is a multiple of 3 because
# L3(2) has a Sylow normalizer 7:3. If a=6, C(L)/L=L3(2)
# exactly, so b=3. But for P, T induces inversion on the Sylow
# EZ/E replaced here by E/P of C(P)/P, so its b is even.
# In the latter case P and L are therefore nonconjugate.
divs=(1,2,3,6)
mP=min(mass(a,b) for a in divs for b in divs if b%2==0)

# The central-line subtotal from turn 8: identity and 98 elements
# of order 3 centralize Z per line (two fixed-point-free rotations
# on V, each with 49 S-conjugates).
mZ=F(6*(1+2*49),343*18)
cases=[mZ+min(mass(3,b) for b in divs if b%3==0),
       mZ+mass(6,3)+mP]
s=min(cases)
D=G*s
assert D.denominator==1 and s>target
print("distinct extra line contribution in a=6 case:",mP)
print("He 7-singular lower bounds for a=3 and a=6:",list(map(str,cases)))
h=2*4**4*(4**2-1)*(4**4-1)
assert G%h==0 and h%7
print("He / Sp4(4).2 index",G//h,"and every 7-free stabilizer:",
      "delta >=",s,"D >=",D,"325*Dmin-89*|He| =",325*D-89*G)
```
