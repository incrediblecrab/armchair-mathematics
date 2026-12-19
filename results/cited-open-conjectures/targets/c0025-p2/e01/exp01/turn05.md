```python
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from collections import defaultdict

# Frobenius: if p^a || |G|, the number of solutions of x^(p^a)=1
# is divisible by p^a. Thus the sum of the reciprocal centralizers
# of ALL pure p-power classes (including 1) has p-integral denominator.
def residue(c, p, a):
    q = p**a
    j = 0
    while c % p == 0:
        c //= p
        j += 1
    assert j <= a
    return p**(a-j) * pow(c, -1, q) % q

target = F(89,325)
N = 90745943887872000
q = 3**10
# Th: 3A has C=3 x G2(3); the 3-central class has centralizer
# 3.[3^8].SL2(3) (order 8*3^10). Allow the remaining centralizer
# every 3- and 5-part compatible with containing the 3-cycle
# centralizer in the involution stabilizer. Its Sylow 2-order is 16:
# the 3-cycle has no fixed vectors on the 8-dimensional spin module.
base = [N, 3*3**6*(3**6-1)*(3**2-1), 8*q]
assert all(N%c == 0 for c in base)
R = sum(residue(c,3,10) for c in base)
# Three classes of order 9, three of order 27. The latter have
# 3-power centralizers (54 and all odd mixed multiples are absent).
# On a faithful binary 8-space, order 9 needs an irreducible 6-space.
# Therefore an even 9-centralizer has 2-part at most 8. There are at
# most two such classes, since A9 has two classes of 9-cycles.
# Allow all these possibilities, not just one proposed fusion.
solutions = []
for k in (1,2):
    sums = defaultdict(list)
    for odd9 in combinations_with_replacement(range(2,11),3-k):
        for ex27 in combinations_with_replacement(range(3,11),3):
            s = sum(3**(10-i) for i in odd9+ex27)
            sums[s].append((odd9,ex27))
    for b,s in product(range(3,11),range(1,4)):
        c3 = 16*3**b*5**s
        if N % c3: continue
        r = (R + residue(c3,3,10)) % q
        choices = [2**h * 3**e for h in range(1,4) for e in range(2,11)]
        for cs in combinations_with_replacement(choices,k):
            left = (-r-sum(residue(c,3,10) for c in cs)) % q
            if left not in sums: continue
            for odd9,ex27 in sums[left]:
                solutions.append((F(left,q),c3,cs,odd9,ex27))
extra = sorted({s[0] for s in solutions})
print("Th: feasible odd-centralizer pure 3-power masses:", len(extra))
print("Lowest:",extra[:12])
# The ATLAS 13-,19-,31-singular classes contribute respectively
# 1/13, 1/19, 2/31; 21A has centralizer 21.
th0 = F(1,13)+F(1,19)+F(2,31)+F(1,21)
if solutions:
    print("minimum certificate tuple:",min(solutions))
    print("lower bound:", th0+extra[0], "margin:",th0+extra[0]-target)
    # The two A9 classes of order 9 have fixed-space dimensions 0,2
    # on the spin module, so if distinct their 2-parts are 2,8;
    # if fused the common 2-part is 8.
    def two_part(c):
        return c & -c
    spin = [u for u in solutions if sorted(map(two_part,u[2])) in ([8],[2,8])]
    vals = sorted({th0+u[0] for u in spin})
    print("Th spin-compatible delta candidates:",len(vals),vals[:25])
    print("Th spin-compatible tuples (j means odd centralizer 3^j):",
          sorted(spin)[:12])

# Ly: independently reconstruct the entire mass of its classes of
# order 25. The 5-central class has C of order 5^(1+4)*720.
# The other 5-class meets 2.A11 at cycle shape (5,5,1), hence its
# centralizer has 2-part 2. Allow all remaining 3- and 5-parts.
# The order-25 centralizers are 5-groups by the element orders.
N = 51765179004000000
q = 5**6
lc = []
for a,b in product(range(8),range(2,7)):
    c = 2*3**a*5**b
    if N % c: continue
    r = (-sum(residue(d,5,6) for d in (N,5**5*720,c))) % q
    for n in range(1,6):
        for js in combinations_with_replacement(range(2,7),n):
            if sum(5**(6-j) for j in js)==r:
                lc.append((F(r,q),c,js))
print("Ly feasible (25 mass, second 5-centralizer, 25 exponents):",lc[:30])
ly0 = F(5,31)+F(2,37)+F(3,67)+F(2,33)
print("Ly unconditional subtotal",ly0,"margin",ly0-target)
```
