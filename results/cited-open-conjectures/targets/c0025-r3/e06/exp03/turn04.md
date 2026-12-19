```python
from fractions import Fraction as F
from math import gcd, prod
from collections import Counter

# ATLAS Fischer graph subdegrees. At each step the commuting neighbors
# carry the next action down the tower; the central kernel is a 2-group.
G = 2**21 * 3**16 * 5**2 * 7**3 * 11 * 13 * 17 * 23 * 29
H = G // 306936
K = H // 31671
L = K // 3510
tower = [(G, 306936, 31671, 275264),
         (H, 31671, 3510, 28160),
         (K, 3510, 693, 2816)]
for order, degree, neighbors, others in tower:
    assert degree == 1 + neighbors + others
    assert order % (degree * neighbors) == order % (degree * others) == 0

def fixed_sylow(p, layer=0):
    order, degree, neighbors, others = tower[layer]
    assert order % p == 0 and order % (p*p) != 0 and degree % p != 0
    # P fixes a base vertex. If p divides a subdegree, the corresponding
    # two-point stabilizer is prime to p, so P fixes no vertex there.
    assert others % p == 0
    return 1 if neighbors % p == 0 else 1 + fixed_sylow(p, layer+1)

for p in (11, 17, 23):
    print("Fixed vertices of a Sylow subgroup of order", p, ":", fixed_sylow(p))
assert [fixed_sylow(p) for p in (11,17,23)] == [3,1,1]
print("Derangements of order divisible by 17 or 23: 0 (unique fixed vertex of P).")

# For 11 the three fixed vertices commute pairwise. N_G(P) induces S3
# on them: the Sylow normalizer is transitive on fixed points of any
# transitive orbit, by Sylow conjugacy in a point stabilizer. Apply
# this once in G and again in H to the two remaining fixed vertices.
# The pointwise triple stabilizer L has successive central 2-kernels
# over PSU6(2): 2.Fi22 acts on the 3510 points with stabilizer 2.U6(2)
# in its Fi22 quotient. Central 2-kernels lift the odd P uniquely.
su6 = 2**15 * prod(2**i - (-1)**i for i in range(2,7))
assert L == 4 * (su6 // gcd(6,3))
# In SU6(2) an 11-element splits as irreducible 5-space plus a line.
# The norm-one scalars of F_(4^5) on the 5-space determine the line
# scalar by determinant one. Divide by the scalar center of order 3.
C0 = 4 * (2**5+1) // gcd(6,3)
e = next(k for k in range(1,11) if pow(4,k,11)==1)
# The five field conjugates give exactly the normalizer action on P.
N0 = C0 * e
N = 6 * N0
assert (C0, e, N0, N) == (44,5,220,1320)
assert (G//N) % 11 == 1

# N' centralizes P (Aut(P) is abelian) and maps onto A3. Each
# 3-cycle therefore has exactly C0 centralizing lifts. The kernel
# of the action of C_G(P) on the triple is P x V4: the three pair
# products of the commuting outer involutions give its three
# nontrivial V4 elements. Thus a 3-cycle permutes V4's nonidentity
# elements freely. Above A3 the centralizer is P x (V4:C3).
def rotate(v):
    return (0,2,3,1)[v]
def mul(x,y):
    i,v,j = x
    k,w,l = y
    for _ in range(j):
        w = rotate(w)
    return ((i+k)%11, v^w, (j+l)%3)
identity = (0,0,0)
def element_order(x):
    y = identity
    for n in range(1,133):
        y = mul(y,x)
        if y == identity:
            return n
    raise AssertionError(x)

hist = Counter()
for i in range(1,11):
    for v in range(4):
        for j in (1,2):
            hist[element_order((i,v,j))] += 1
assert hist == {33:80}
# A transposition image fixes a vertex; the identity fixes all three.
# For order 33, the centralizer maps onto C3 with kernel P, hence
# has order 33. Since 33 forces a 3-cycle image, these are ALL
# order-33 classes as well as ALL 11-divisible derangements.
count11 = (G//N)*sum(hist.values())
assert count11 == 2*(G//33)
sub = F(count11,G) + F(2,29)
print("11-divisible derangements per P by order:", dict(hist))
print("33A, 33B: centralizers 33,33; subtotal", F(count11,G))
print("29A, 29B: centralizers 29,29; subtotal", F(2,29))
print("Certified subtotal:", sub, "; still needed for 89/325:", F(89,325)-sub)
```
