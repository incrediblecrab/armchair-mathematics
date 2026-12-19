```python
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import comb

# Recover both graph-character rows on the entire elementary abelian
# frame group V, not just on products of one or two frame generators.
gen = sum(1 << i for i in (0, 1, 5, 6, 7, 9, 11))
C = [0]
for i in range(12):
    C += [w ^ (gen << i) for w in C]
C = [w | ((w.bit_count() & 1) << 23) for w in C]
bywt = {}
for w in C:
    bywt.setdefault(w.bit_count(), []).append(w)
assert {k: len(v) for k,v in bywt.items()} == {0:1, 8:759, 12:2576, 16:759, 24:1}
octads = bywt[8]
pairs = [(1 << a) | (1 << b) for a,b in combinations(range(24), 2)]

# V = F2^24/C. On a fiber of exact support B, the frame generators
# indexed by B fix every vertex. In the quotient by their span, each
# nonzero coset has a representative using 1, 2, or 3 outside positions.
# None fixes x: for 1 the image is a nonneighbor; for 2 it is a distinct
# neighbor (turn 4); for 3 a fixed x would equate those two images.
# Verify the covering claim for representatives of both M24 support orbits.
basis = sorted(C, reverse=True)
piv = {}
for a in basis:
    while a and a.bit_length() in piv:
        a ^= piv[a.bit_length()]
    if a:
        piv[a.bit_length()] = a

def red(a, p):
    for i in sorted(p, reverse=True):
        if a & (1 << (i-1)):
            a ^= p[i]
    return a

for B, expected in [(pairs[0],1024), (octads[0],32)]:
    p = piv.copy()
    for i in range(24):
        if (B >> i) & 1:
            a = red(1 << i, p)
            if a:
                p[a.bit_length()] = a
    outside = [i for i in range(24) if not ((B >> i) & 1)]
    reps = {red(sum(1 << i for i in J), p) for k in range(4)
            for J in combinations(outside, k)}
    assert len(reps) == 2**(24-len(p)) == expected
    print("support size, orbit size, fiber size:", B.bit_count(), len(reps), expected)

# Each fiber is therefore one regular quotient V/<t_i:i in B>.
# A weight w in V^* = C occurs once in it iff w is disjoint from B.
# M24 is transitive on codewords of each weight.
weights = sorted(bywt)
capacity = {}
for k in weights:
    w = bywt[k][0]
    capacity[k] = (24 if w == 0 else 0) + sum(not (w & B) for B in pairs+octads)
print("per-codeword multiplicities in pi (including trivial constituent):", capacity)
assert sum(len(bywt[k])*capacity[k] for k in weights) == 306936

# Fourier coefficient sums for products of j distinct frame generators.
# M24 is 5-transitive; j<=4 also suffices to represent every coset.
def fourier(j,k):
    mask = (1 << j)-1
    return sum((-1)**((w & mask).bit_count()) for w in bywt[k])

A = [[fourier(j,k) for k in weights] for j in range(5)]
tr = [57477, 5865, 1157]
solutions = []
for m16 in range(capacity[16]+1):
    for m12 in range(capacity[12]+1):
        den = A[0][1] - A[1][1]
        num = tr[0]-tr[1] - (A[0][2]-A[1][2])*m12 - (A[0][3]-A[1][3])*m16
        m8, rem = divmod(num, den)
        if rem or not 0 <= m8 <= capacity[8]:
            continue
        m0 = tr[0] - A[0][1]*m8 - A[0][2]*m12 - A[0][3]*m16
        m = [m0,m8,m12,m16,0]
        if 0 <= m0 < capacity[0] and all(sum(a*b for a,b in zip(row,m)) == t
                                         for row,t in zip(A,tr)):
            solutions.append(m)
assert len(solutions) == 1
m, = solutions
h = [capacity[k] - (k==0) - x for k,x in zip(weights,m)]
print("weights:", weights, "chi57477 multiplicities:", m, "chi249458 multiplicities:", h)
for j,row in enumerate(A):
    a,b = (sum(x*y for x,y in zip(row,col)) for col in (m,h))
    print("frame product length, ordinary traces, fixed vertices:", j, (a,b), 1+a+b)

# Strengthen turn 7: it is already the order-THREE power of the
# 3.21 frame permutation that forces the zero. Its seventh power has
# eight 3-cycles, so fixes neither a position, a pair, nor an octad.
shape = [3]*8
sizes = {0}
for l in shape:
    sizes |= {s+l for s in sizes}
assert not sizes.intersection({1,2,8})
print("fixed-point-free order-three lift: pi(g)=0; also pi(x)=0 whenever g is a power of x")

# Count one such M24 class conservatively, without assuming its
# ATLAS centralizer. A commuting frame permutation permutes the 8
# cycles. The kernel consists of rotations with ternary exponent
# vectors of length 8. M24's minimum degree 8 implies minimum Hamming
# weight at least 3. Disjoint radius-one balls bound its dimension.
d = max(i for i in range(9) if 3**i*(1+2*8) <= 3**8)
from math import factorial, gcd
M24 = 244823040
cmax = gcd(3**d*factorial(8), M24)
G = 2**21*3**16*5**2*7**3*11*13*17*23*29
N = 2**11*M24
known = F(5474,37323)
# The inverse images of frame elements of orders 3 and 21 are disjoint.
increment = F(N,21*G) + F(N,cmax*G)
print("3^8 centralizer divides:", cmax)
print("two smooth preimages give delta >=", known+increment,
      "remaining uncertified gap:", F(89,325)-known-increment)
```
