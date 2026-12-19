```python
from fractions import Fraction as F
from itertools import product

G = 2**10 * 3**3 * 5**2 * 7**3 * 17  # He
I = (1,0,0,1)

def mul(A,B):
    a,b,c,d = A
    e,f,g,h = B
    return ((a*e+b*g)%7,(a*f+b*h)%7,(c*e+d*g)%7,(c*f+d*h)%7)

def closure(gens):
    S, work = {I}, [I]
    while work:
        A = work.pop()
        for B in gens:
            C = mul(A,B)
            if C not in S:
                S.add(C)
                work.append(C)
    return S

Q = closure([(2,0,0,4),(0,1,1,0),(2,0,0,2)])
assert len(Q)==18
def line(x,y):
    i = pow(x or y,-1,7)
    return (x*i%7,y*i%7)

# E is the inverse image of a projective line in the extraspecial
# Sylow 7-subgroup S. Test BOTH the rotation axis and the reflection
# axis from the actual faithful 2-dimensional (3 x S3)-module.
rows = []
for x,y in [(1,0),(1,1)]:
    orbit, scalars, residual = set(),set(),set()
    for a,b,c,d in Q:
        u,v=(a*x+b*y)%7,(c*x+d*y)%7
        orbit.add(line(u,v))
        if line(u,v)==(x,y):
            scalars.add(u)  # x=1
            if u==1:
                residual.add((a*d-b*c)%7)
    rows.append((orbit,scalars,residual))
    print("line",(x,y),"orbit",sorted(orbit),
          "scalars on E/Z",sorted(scalars),
          "determinants fixing E/Z pointwise",sorted(residual))
assert rows[0][0].isdisjoint(rows[1][0])
assert all(6 not in sc for _,sc,_ in rows)

# For either E choose an invariant complement P to Z(S) in E
# for its coprime line stabilizer in Q (Maschke). P cannot be a
# Sylow center: if P=Z(S'), then E <= S', since S' is the normal
# Sylow in C_G(P). S,S' act on E as full transvection groups on
# different axes, so N_G(E) induces -I. Such a lift normalizes
# the preimage of the transvection group induced by S. Adjust
# by that preimage to normalize S by Sylow conjugacy. The
# adjusted lift still induces -1 on E/Z, contradicting the table.
assert (6,0,0,6) in closure([(1,1,0,1),(1,0,1,1)])

# Moreover the TWO resulting noncentral lines P1,P2 cannot fuse.
# If they fused, C_S(P1)=E1 and C_S(P2)=E2 would fuse by Sylow
# conjugacy in C_G(P2): the 7-part of each centralizer is exactly
# 49 because the line is not a Sylow center. But conjugate E1,E2
# normal in S are conjugate by N_G(S): adjust the conjugator in
# N_G(E2) to match the Sylows S^g and S. Their Q-orbits differ.
#
# For each noncentral P, C_G(P)/P has 7-part exactly 7. Its Sylow
# automizer order b is divisible by the size of the residual group
# computed above, since that group fixes P and acts by determinant
# on E/P. The mass for a conjugate 7-part generating P is exactly
# (6/(7a))*(1-6/(7b)), a=|N(P):C(P)| dividing 6.
divs=(1,2,3,6)
bounds = [min(F(6,7*a)*(1-F(6,7*b))
              for a,b in product(divs,repeat=2) if b%len(res)==0)
          for _,_,res in rows]
# Central-line bound uses the identity and 2*49 conjugates of
# nontrivial determinant-one rotations (turn 8).
bounds.append(F(33,343))
print("three pairwise nonconjugate 7-part masses >=",list(map(str,bounds)))

# A stabilizer with |H|_7 <= 7 hits at most one of these types.
# If 17 is absent it misses the disjoint two classes of order 17.
s=sum(sorted(bounds)[:2])+F(2,17)
D=G*s
assert D.denominator==1 and 325*D>89*G
print("He: every 17-free H of 7-part at most 7:",
      "delta >=",s,"D >=",D,"325*Dmin-89|G| =",325*D-89*G)
h=4*20160*6  # 2^2.L3(4).S3
assert G%h==0 and h%49 and h%17
print("includes He / 2^2.L3(4).S3, index",G//h)
```
