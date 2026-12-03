```python
from fractions import Fraction as F
from collections import Counter
from itertools import permutations, product
import numpy as np

# Determine the entire 13-divisible contribution, including the distinction
# between order-39 classes that fix points and those that do not.
G = 2**21 * 3**16 * 5**2 * 7**3 * 11 * 13 * 17 * 23 * 29
p, degree, commuting, noncommuting = 13, 306936, 31671, 275264
assert G % p == 0 and G % (p*p) != 0
assert (degree % p, commuting % p, noncommuting % p) == (6, 3, 2)

# ATLAS Monster local data: C_M(z)=3.Fi24' for z in 3A;
# C_M(13A)=13 x L3(3), and |C_M(13B)|=13^3 * 24.
# A Sylow P of G lifts uniquely to order 13 in its preimage in 3.G.
# Thus |C_M(z) intersect C_M(P)| = 3*|C_G(P)|.
# P fixes a Fischer vertex and, since 275264 = 2 mod 13, also
# a noncommuting vertex. Their product in G has order 3 and commutes
# with P. Hence 9 divides the intersection order, ruling out 13B.
assert (13**3 * 24) % 9 != 0

# For 13A the remaining calculation is in L3(3)=SL3(3).
# Enumerate it and test both nonidentity order-3 Jordan types.
a = np.array(list(product(range(3), repeat=9)), dtype=np.int16).reshape(-1,3,3)
u,v,w = a[:,0,:],a[:,1,:],a[:,2,:]
det = (u*np.cross(v,w)).sum(axis=1)
sl = a[det % 3 == 1]
I = np.eye(3, dtype=np.int16)
assert len(sl) == 5616
order3 = ((sl @ sl @ sl) % 3 == I).all(axis=(1,2)) & (sl != I).any(axis=(1,2))
sizes = []
for k in (0,1):
    z = I.copy()
    z[0,1], z[1,2] = 1,k
    c = int((((sl @ z - z @ sl) % 3) == 0).all(axis=(1,2)).sum())
    sizes.append(c)
assert sum(len(sl)//c for c in sizes) == int(order3.sum())
print("SL3(3) order-3 centralizers:", sizes)

# Write |C_G(P)|=13*b. The Monster calculation gives b=c/3.
# Write e=[N:C], a divisor of 12. N is transitive on the P-fixed
# vertices by Sylow conjugacy inside a vertex stabilizer. Their number
# f therefore divides b*e, is 6 mod 13, and [G:N] is 1 mod 13.
possible = []
for c in sizes:
    b = c//3
    for e in range(1,13):
        N = 13*b*e
        if 12%e or G%N or (G//N)%13 != 1:
            continue
        for f in range(6,b*e+1,13):
            if (b*e)%f == 0:
                possible.append((b,e,f))
print("Possible (|C|/13,[N:C],fixed vertices):", possible)
assert {f for b,e,f in possible} == {6}

# On those six vertices each vertex has exactly 2 noncommuting
# neighbors (2 mod 13). Each noncommuting edge lies in its Fischer
# triple, so the noncommuting graph is two disjoint triangles. Their
# transpositions generate S3 x S3 in C_{Fi24':2}(P), faithfully on
# the six vertices; its equal-parity subgroup of order 18 lies in G.
possible = [(b,e,f) for b,e,f in possible if b >= 18]
assert possible == [(18,12,6)]
N = 13*18*12
print("|N_G(P)|, |C_G(P)|:", N, 13*18)

# Consequently the full outer centralizer is exactly P x S3 x S3.
# For a nontrivial P-component no other vertices can be fixed.
perms = list(permutations(range(3)))
one = (0,1,2)
def sign(x):
    return sum(x[i]>x[j] for i in range(3) for j in range(i+1,3)) % 2
def compose(x,y):
    return tuple(x[j] for j in y)
def power(x,n):
    y = one
    for _ in range(n):
        y = compose(y,x)
    return y
def fix(x):
    return sum(i==j for i,j in enumerate(x))
def order(i,a,b):
    return next(n for n in range(1,79)
                if i*n%13==0 and power(a,n)==power(b,n)==one)

# Independent odd-order support check in this explicit outer centralizer:
# an outer square root of g must commute with g and therefore with P.
fischer = {(a,b) for a,b in product(perms,repeat=2)
           if (sign(a) and b==one) or (sign(b) and a==one)}
assert len(fischer)==6
roots = set()
for i,a,b in product(range(13),perms,perms):
    if sign(a)==sign(b):
        continue
    n = order(i,a,b)//2
    if n%2 and i*n%13==0 and (power(a,n),power(b,n)) in fischer:
        roots.add((2*i%13,power(a,2),power(b,2)))

hist = Counter()
for i,a,b in product(range(1,13),perms,perms):
    if sign(a)!=sign(b):
        continue
    n, f = order(i,a,b), fix(a)+fix(b)
    if n%2:
        assert ((i,a,b) in roots)==(f>0)
    hist[n,f]+=1
print("(order,fixed vertices): number per Sylow P:", sorted(hist.items()))
d13 = sum(F(v,N) for (n,f),v in hist.items() if f==0)
assert d13==F(2,117)
# A deranging pair consists of two 3-cycles, so its centralizer in
# the equal-parity subgroup is C3 x C3; adjoining P gives order 117.
print("13-divisible zero classes:", int(117*d13),
      "order-39 classes with centralizer 117 each; subtotal:", d13)
print("All 13- and 39-elements passed the outer square-root check.")
d = F(2,29)+F(2,33)+d13
print("Certified disjoint subtotal:", d, "=", int(G*d), "/", G)
print("Still needed from orders supported on {2,3,5,7}:", F(89,325)-d)
```
