```python
from fractions import Fraction as F
from itertools import product

# Recover the entire restriction of the permutation character to a Sylow
# 7-subgroup P. This also checks the exceptional parameter case of turn 13
# independently, without using the 5-sector or assuming P has exponent 7.
n, p = 306936, 7
fixed = 21  # turn 9: every order-7 subgroup in a vertex stabilizer fixes 21
# P is nonabelian of order 343 (turn 12); put Z=Z(P), Q=P/Z.
# Z fixes nothing: it cannot be conjugate to the vertex-stabilizing U,
# since their centralizers have different 7-parts. Each point stabilizer
# in P is therefore trivial or a noncentral group of order 7.
#
# For each line L of Q its preimage E is abelian of order 49. If it
# contains a point-stabilizing U, it is elementary abelian, and P
# conjugates U to all seven complements of Z in E. The fixed sets of
# these complements are disjoint: no vertex stabilizer has order
# divisible by 49. So each such L accounts for exactly 7*21 vertices.
# All unaccounted vertices lie in regular orbits of length 343.
solutions = [(t, (n-p*fixed*t)//p**3) for t in range(p+2)
             if (n-p*fixed*t) % p**3 == 0]
assert solutions == [(2,894)]
t, regular = solutions[0]
print("point-stabilizing lines among the eight lines of Q:", t)
print("regular P-orbits:", regular)
# In a P/U orbit, U fixes |N_P(U):U|=7 points.
copies = fixed//p
print("pi restricted to P: 894 regular characters plus",
      copies, "copies of each of two degree-49 coset characters")
assert regular*p**3 + t*copies*p**2 == n

# The two corresponding elementary abelian E generate P. P has class
# two, with commutators of exponent 7, so P itself has exponent 7.
# Enumerate the Heisenberg model (a,b,c); the good lines may be chosen
# as the two coordinate axes in Q. Verify the character and orbit count.
from collections import Counter
values = Counter()
for a,b,c in product(range(p), repeat=3):
    identity = (a,b,c) == (0,0,0)
    good = (a==0) != (b==0)
    values[n if identity else fixed if good else 0] += 1
assert sum(f*m for f,m in values.items()) == p**3*(regular+t*copies)
print("fixed vertices -> number of P-elements:", dict(sorted(values.items())))

# The N_G(P)-image A in GL(Q) interchanges the two good lines. Indeed,
# pick point-stabilizing U_i in their preimages E_i. They are G-conjugate
# since they are Sylows in conjugate vertex stabilizers. Adjust a conjugator
# in C_G(U_2) to carry E_1 to E_2 (Sylows of the centralizers), then in
# N_G(E_2) to normalize P (Sylows of that normalizer). Thus |A| is twice
# the order of its diagonal subgroup D in this basis.
#
# First-coordinate projection of D has image of order a_U: elements
# preserving E_1 can be adjusted by P to preserve U_1, and conversely
# Sylow conjugacy as above realizes the whole automizer of U_1. The
# kernel of this projection acts faithfully on Z by determinant. Its
# order is exactly c=3 or 6 according as C_G(U_1) induces A7 or S7
# on the seven labels: Z maps to the 7-cycle group in that image,
# whose automizer has order c. Every such automorphism lifts, first
# by Sylow conjugacy in the preimage of the 7-cycle group to normalize
# E_1, then by the Frattini argument of turn 12 to normalize P with
# the same diagonal actions on U_1 modulo Z and on Z.
#
# Hence |A|=2*a_U*c and b=|A|/a_Z. In particular the troublesome
# triple (a_U,a_Z,b)=(6,6,3) is impossible just by counting orbits.
cases = []
for au,az,(image,c,ratio) in product((3,6), (1,2,3,6),
                                     (("A7",3,F(1,9)), ("S7",6,F(11,36)))):
    b, rem = divmod(2*au*c, az)
    if rem or 48%b or b%3:
        continue
    mass_u = F(6,7*au)*ratio
    mass_z = F(6,7*az)*(1-F(48,49*b))
    cases.append((mass_u+mass_z, au, az, b, image))
seven, *params = min(cases)
known, gap = F(5474,37323), F(118669,933075)
assert seven > gap
print("least allowed U+Z zero mass:", seven, "parameters (a_U,a_Z,b,image):", params)
print("delta >=", known+seven, "excess over 89/325 >=", seven-gap)
```
