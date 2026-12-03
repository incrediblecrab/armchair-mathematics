```python
from fractions import Fraction as F
from math import gcd

target = F(89, 325)
G = 2**15 * 3**10 * 5**3 * 7**2 * 13 * 19 * 31
H = 2**9 * 181440
degree, rem = divmod(G, H)
assert rem == 0 and degree % 9 == degree % 5 == degree % 7 == 0

# Sharpen turn 4 on odd prime-power elements h of H. Their orbits
# outside Fix(h) have size divisible by p, so f(h)=0 mod p. Since h
# fixes t, round the old lower bound f_E up to a positive multiple of p.
# In an E-coset above an odd-order representative of A9, the odd lifts
# are one E-class (Schur-Zassenhaus); their fraction is 1/|C_E(h)|.
# If d=dim Fix(E/Z), then |C_E(h)|=2^(1+d): an odd-order map cannot
# interchange the two lifts of a fixed vector. The old f_E=1+2m
# counts both lifts of each fixed nonzero singular vector and t.

# Compute d and m in BOTH spin modules on the three types needed.
# On the deleted module, eigenvalue exponents occur in four pairs
# +/-a_i. The two half-spin modules have weights (sum +/-a_i)/2
# of even/odd sign parity. Division by 2 is harmless at odd order.
# Eigenspace fixed by an odd-order isometry is nondegenerate.
from itertools import product
def spin_dims(a, k):
    return [sum(sum(s*x for s,x in zip(signs,a)) % k == 0
                for signs in product((1,-1), repeat=4)
                if signs.count(-1)%2 == parity) for parity in (0,1)]

# (cycle type, order, A9 proportion, eigenvalue half-list, m from turn 3)
rows = [
    ("9", 9, F(2,9), [1,2,3,4], 0),
    ("5.1^4", 5, F(1,60), [1,2,0,0], 0),
    ("7.1^2", 7, F(1,7), [1,2,3,0], 2),
]
spin_bound = F(2909217,13181440)
for name,k,weight,a,m in rows:
    dims = spin_dims(a,k)
    p = 3 if k==9 else k
    old = 1+2*m
    new = p*((old+p-1)//p)
    # The 9-cycle type splits equally in A9 and an odd permutation
    # exchanges its spin columns. On the other two types d is the same.
    assert name=="9" or dims[0]==dims[1]
    odd_mass = weight * sum(F(1,2**(1+d)) for d in dims)/2
    gain = odd_mass*(F(1,old)-F(1,new))
    spin_bound += gain
    print("Th",name,"spin fixed dimensions",dims,"odd H-mass",odd_mass,
          "fixed-point lower bound",old,"->",new,"gain",gain)

th_bound = min(F(68479033,173995008), spin_bound)
print("Th degree",degree,"improved spin bound",spin_bound,
      "uniform bound",th_bound,"excess",th_bound-target)

for name,n,b in [
    ("ON",2**9*3**4*5*7**3*11*19*31,F(2030,6479)),
    ("Ly",2**8*3**7*5**6*7*11*31*37*67,F(813368,2536017)),
    ("Th",G,th_bound),
]:
    # D is a multiple of the full 2-part of |G| since each missed
    # class has odd centralizer. Round up using this divisibility.
    two = n & -n
    x = n*b/two
    Dmin = two*(-(-x.numerator//x.denominator))
    print(name,"|G|",n,"lower bound on delta",b,"D >=",Dmin,
          "325D-89|G| >=",325*Dmin-89*n)
    assert 325*Dmin>89*n
```
