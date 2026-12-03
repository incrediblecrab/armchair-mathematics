```python
from collections import Counter
from itertools import combinations
from math import comb, prod
from functools import reduce
from operator import xor
import numpy as np
import sympy as sp

# A site is (three cyclic coordinates, two binary coordinates).
def sequence(q):
    m = 3*q//4 + 1
    sites = {}
    for i, counts in enumerate(([m]*4, [q-5,1,1,1], [q-5,1,1,1], [q-1])):
        for t, c in enumerate(counts):
            g = tuple(int(i == j) for j in (1,2,3)) + (t >> 1, t & 1)
            sites[g] = c
    assert sum(sites.values()) == 6*q-1 and all(c % 2 for c in sites.values())
    return sites

# Independent indexed DP on the entire 47-term sequence, not just its zero fiber.
q = 8
sites = sequence(q)
A = np.zeros((3*q+1,q,q,q,2,2), dtype=np.int64)
A[0,0,0,0,0,0] = 1
assert 2**sum(sites.values()) < 2**63
for g, c in sites.items():
    for _ in range(c):
        A[1:] += np.roll(A[:-1], g, axis=(1,2,3,4,5))
assert A[3*q].sum() == comb(6*q-1,3*q)
print("full DP q=8: N_8, N_24 =", int(A[q,0,0,0,0,0]), int(A[3*q,0,0,0,0,0]))

# The thirteen residual lifts are identical at every dyadic q >= 8.
carries = Counter()
for R in combinations(sites, 6):
    s = tuple(map(sum, zip(*R)))
    if all(v % 2 == 0 for v in s):
        carries[tuple(v//2 for v in s[:3])] += 1
print("six-subset carry histogram:", dict(carries))

# Check the actual repair layer of the divided pair sequence at q=8.
d = q//2
B = [g[:3] for g,c in sites.items() for _ in range(c//2)]
layer = Counter(tuple(v % d for v in map(sum,zip(*U))) for U in combinations(B,3*d-3))
print("B multiplicities:", dict(Counter(B)))
print("repair layer size, multiplicity of required (-1,-1,0):",
      len(layer), layer[(d-1,d-1,0)])

# Each positive coordinate occurs fewer than q times, so N_{3q} is exactly
# the number of four omissions at zero with XOR zero (the whole fiber has XOR zero).
patterns = [z for z in __import__('itertools').combinations_with_replacement(range(4),4)
            if reduce(xor,z,0) == 0]
def omissions(c):
    return sum(comb(n,4) for n in c) + sum(comb(a,2)*comb(b,2) for a,b in combinations(c,2)) + prod(c)

print("four-omission tag patterns:", patterns)
for q in (8,16,32,64,128):
    m = 3*q//4+1
    n = omissions([m]*4)
    assert 4*n == comb(4*m,4) + 3*comb(2*m,2)
    if q == 8:
        assert n == A[24,0,0,0,0,0]
    print("q, length, balanced N_3q:", q, sum(sequence(q).values()), n)

# Symbolic leading coefficient, allowing arbitrary limiting proportions.
a = sp.symbols("a0:4")
leading = sum(prod(a[i]**z.count(i)/sp.factorial(z.count(i)) for i in range(4))
              for z in patterns)
W = [sum((-1)**((i & j).bit_count()) * a[i] for i in range(4)) for j in range(4)]
assert sp.expand(96*leading - sum(w**4 for w in W)) == 0
print("balanced leading coefficient:", leading.subs(dict.fromkeys(a,sp.Rational(3,4))))

# Distinguish asymptotic optimality from exact finite-q optimality.
for q in (8,16,32,64):
    total = 3*q+4
    profiles = ((a,b,c,total-a-b-c)
                for a in range(1,total//4+1,2)
                for b in range(a,(total-a)//3+1,2)
                for c in range(b,(total-a-b)//2+1,2))
    print("q, exact odd-redistribution minimum and a sorted minimizer:",
          q, min((omissions(p),p) for p in profiles))
```
