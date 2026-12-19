```python
from fractions import Fraction as Q
from itertools import product
from math import gcd, lcm, prod

# Extract just four families of unitary classes needed for short certificates.
# A (d,k) block uses one orbit of length d under a -> -2a, with one
# Jordan block of size k at each eigenvalue. Distinct blocks here use
# distinct orbits. For these parameters the GU centralizer factor is
# 2^(d(k-1))*(2^d-(-1)^d).
L = lcm(*(2**d-(-1)**d for d in range(1,7)))
orbits = {}
for d in range(1,7):
    m = 2**d-(-1)**d
    seen = set()
    orbits[d] = []
    for a in range(m):
        xs = []
        while a not in seen:
            xs.append(a*(L//m))
            seen.add(a)
            a = -2*a % m
        if len(xs)==d:
            orbits[d].append(tuple(xs))

def mass(blocks, order, fixed):
    nclasses = 0
    for os in product(*(orbits[d] for d,k in blocks)):
        if len(set(os))!=len(os):
            continue
        if sum(k*sum(o) for (d,k),o in zip(blocks,os)) % L:
            continue  # determinant is not 1
        base = os[0][0]
        semisimple = L//gcd(L, *(x-base for o in os for x in o))
        unipotent = 1 << (max(k for d,k in blocks)-1).bit_length()
        # A length-one orbit with a single Jordan block contributes
        # one isotropic eigenline iff its block has size greater than 1.
        f = sum(d==1 and k>1 for d,k in blocks)
        if (semisimple*unipotent,f)==(order,fixed):
            nclasses += 1
    c = prod(2**(d*(k-1))*(2**d-(-1)**d) for d,k in blocks)
    w = Q(3*nclasses,c)  # condition GU on determinant 1; scalars act trivially
    print("blocks", blocks, "projective order", order, "fixed lines", fixed,
          "GU classes", nclasses, "centralizer", c, "PSU mass", w)
    return w

p7 = mass([(6,1)],7,0)
p11 = mass([(5,1),(1,1)],11,0)
a = mass([(4,1),(1,2)],10,1) + mass([(3,1),(1,2),(1,1)],18,1)
assert (p7,p11,a)==(Q(1,7),Q(2,11),Q(19,90))

H22 = 2*9196830720
N22 = H22*3510
N23 = 2*N22*31671
N24 = N23*306936
assert all(H22 % k==0 and (H22//k)%11!=0 for k in (693,2816))
assert 3510%7==3
K = 3**9*prod(3**(2*i)-1 for i in (1,2,3))//2
assert (31671-3510-1)*K==2*N22

# Verify the degree and the Gram types for the common-neighbor action
# of K=Omega_7(3). Witt extension gives one orbit per Gram type:
# determinant and spinor norm can be adjusted on the orthogonal complement.
lines = [v for v in product(range(3),repeat=7)
         if sum(i*i for i in v)%3==1 and next(i for i in v if i)!=2]
base = (1,0,0,0,0,0,0)
subdegrees = [1, sum(v[0]==0 for v in lines),
              sum(v!=base and v[0]!=0 for v in lines)]
assert sum(subdegrees)==len(lines)==351
print("common-neighbor subdegrees:", subdegrees)

# F is the fixed count for a uniform group element; X is the fixed count
# for a uniform point-stabilizer element. Size bias gives E[F b(F)]=E[b(X)].
# In H22 write f for the number fixed among the 693 commuting neighbors.
# The unitary line action has E f=1, E f^2=3. Also X22 >= 1+f.
# Tangency at 3: 1/(1+f)=(7-f)/16+(f-3)^2/(16*(1+f)).
B22 = Q(1,4) + a/8

# Delta23 >= E_H22[1/(1+X22)]. The secant (8-X22)/20 is a lower
# bound at every integer X22, with surplus 3/20 at X22=1.
# Both lifts of the projective order-11 elements have X22=1:
# neither ordered distinct-pair stabilizer in Fi22 has order divisible by 11.
B23 = Q(1,4) + 3*p11/20

# 1/(3+f) = 1/3 - f/(3*(3+f)); use the tangent to 1/(3+f) at 3,
# retaining the surplus at f=1. For projective order 7, one of the
# two lifts has order 7 and fixes at least 3 points (3510 mod 7).
upper = Q(5,18) - a/108 - p7/2*(Q(1,3)-Q(1,5))
A = (1-upper)/2  # lower bound on E_Fi22[1/(2+F22)]

# In H23 let f=F22 and let y count fixed noncommuting neighbors; y is
# even. Subtracting y/((2+f)*(4+f)) from 1/(2+f) bounds 1/(2+f+y)
# below. Weighting by y moves the expectation to the pair stabilizer K,
# where f >= the fixed count h on its 351 common neighbors.
# Here E h=1, E h^2=3. The function b(h)=2/(h+2)-1/(h+4) is convex,
# so E[h*b(h)] >= b(3) by size-biased Jensen.
correction = (1-(Q(2,5)-Q(1,7)))/8
assert correction==Q(13,140)
B24 = A-correction

for name,n,N,b in [("Fi22",3510,N22,B22),("Fi23",31671,N23,B23),
                   ("Fi24'",306936,N24,B24)]:
    dmin = -((-b.numerator*N)//b.denominator)
    assert 325*dmin > 89*N
    print(name, "degree", n, "order", N, "delta >=", b,
          "margin >=", b-Q(89,325), "D >=", dmin,
          "325D-89|G| >=", 325*dmin-89*N)
```
