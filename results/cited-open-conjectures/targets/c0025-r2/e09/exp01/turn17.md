```python
from itertools import product
from fractions import Fraction as F

# Resolve the order-9 fusion for J3/L2(19). Local inputs: S is
# Sylow of order 243 with N(S)=S:8 of shape 3^(2+1+2):8;
# C(3A)=3.A6, C(3B)=S, |C(8)|=8 and |C(2)|_3=3.
# Each 3B element is central in בדיוק one Sylow, its centralizer.
# Hence S has 8 central elements of order 3, transitively permuted
# by C8. Its center Z is C3^2: if it had any central order 9,
# all four lines would have central cube roots, forcing |Z|>=81
# and S/Z cyclic, contrary to S nonabelian.
#
# The action of C8 on S/Z (order 27) is faithful: otherwise its
# involution fixes that quotient, giving >=27 fixed lifts by
# coprime action. If S/Z were abelian it would be elementary
# (the other abelian groups of order 27 have no order-8
# automorphism). It would split as a primitive 2-space W and a
# sign line, since C8 fixes nothing. The commutator then maps
# wedge^2(W + sign) onto Z, forcing Z ~= W tensor sign.
# But the cube map to Z would be linear (class 2, commutators of
# exponent 3) and zero since W tensor sign is not isomorphic to W.
# This contradicts order 9 in S. Thus S/Z is extraspecial of
# order 27 and exponent 3 (the exponent-9 group has a characteristic
# order-9 subgroup of elements killed by 3, precluding an order-8
# action on its Frattini quotient).
#
# Write x,y for lifts of a basis of V=S/Phi(S), c for the
# commutator defined by yx=xyc. Set cx=xcu and cy=ycv, u,v in Z.
# These commutators span Z by irreducibility and class 3. Hence
# u,v are a basis. Also c^3=1, from commuting y with central x^3.
# On V pick coordinates F9 with i^2=-1 and generator acting by
# multiplication by 1+i. On Z, in basis u,v, it acts by the same
# matrix times its determinant -1. Enumerate *all* choices of
# the central cubes x^3,y^3 compatible with this equivariance.

def M(i,j):
    return (i-j)%3,(i+j)%3

def mul(A,B,X,Y):
    i,j,k,l,m=A
    r,s,t,a,b=B
    # Collect using yx=xyc, cx=xcu, cy=ycv.
    return ((i+r)%3,(j+s)%3,(k+t+j*r)%3,
            (l+a+k*r+j*(r*(r-1)//2)+((i+r)//3)*X[0]+((j+s)//3)*Y[0])%3,
            (m+b+r*(j*(j-1)//2)+s*(k+j*r)+((i+r)//3)*X[1]+((j+s)//3)*Y[1])%3)

E=(0,)*5
vec=list(product(range(3),repeat=2))
valid=[]
for X,Y in product(vec,repeat=2):
    cubes={}
    for i,j in vec:
        g=(i,j,0,0,0)
        h=mul(mul(g,g,X,Y),g,X,Y)
        assert h[:3]==(0,0,0)
        cubes[i,j]=h[3:]
    if all(cubes[M(*w)]==tuple(-k%3 for k in M(*cubes[w])) for w in vec):
        valid.append((X,Y))
print("compatible (x^3,y^3) in the commutator basis:",valid)
assert len(valid)==1

X,Y=valid[0]
S=list(product(range(3),repeat=5))
def times(g,h):
    return mul(g,h,X,Y)
def power(g,n):
    h=E
    for _ in range(n):
        h=times(h,g)
    return h

cyclic=set()
for g in S:
    if power(g,3)!=E:
        assert power(g,9)==E
        cyclic.add(frozenset(power(g,j) for j in range(9)))
orbits=[]
while cyclic:
    A=next(iter(cyclic))
    orbit={frozenset(times(times(power(h,8),a),h) for a in A) for h in S}
    assert orbit<=cyclic
    cyclic-=orbit
    cube_lines={frozenset(power(a,3) for a in B) for B in orbit}
    assert len(cube_lines)==1
    orbits.append((len(orbit),cube_lines.pop()))
print("S-orbit sizes on cyclic order-9 subgroups:", [n for n,_ in orbits])
assert len(orbits)==len({P for _,P in orbits})==4
# Thus the four S-orbits are distinguished exactly by the cube
# line, and C8 transitive on central lines fuses them all.
# Every order-9 cyclic subgroup is therefore J3-conjugate into
# L2(19). Its order-3 elements are all cubes (torus of order 9)
# and hence all 3B. The torus of order 10 and unipotent groups
# meet every ambient cyclic type of orders 2,5,10,19 (turn 3).
G=50_232_960
zeros={"3A":F(1,1080),4:F(1,96),6:F(1,24),8:F(1,8),
       12:F(1,12),15:F(2,15),17:F(2,17)}
s=sum(zeros.values())
D=G*s
assert D.denominator==1 and 325*D>89*G
print("J3/L2(19), either embedding, index",G//3420,
      "complete zeros (integer denotes every class of that order):",list(zeros),
      "exact D",D,"delta",s,"325D-89|G|",325*D-89*G)
```
