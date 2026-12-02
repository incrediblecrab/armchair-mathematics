```python
from itertools import product, combinations
from math import comb, prod
from fractions import Fraction
from sympy.polys.rings import ring
from sympy import ZZ

types = sorted((a for a in product(range(3), repeat=4) if sum(a) <= 6), key=sum)
pred = {
    b: [(a, tuple(i for i in range(4) if a[i] == 0 and b[i] == 1))
        for a in types if a != b and all(x <= y for x, y in zip(a, b))]
    for b in types
}

def gamma(n):
    dp = {types[0]: {0: 1}}
    flag = [1] + [0]*63
    for b in types[1:]:
        bit = 1 << (sum(b)-1)
        counts = {}
        for a, new_singletons in pred[b]:
            mult = prod(n[i] for i in new_singletons)
            for mask, count in dp[a].items():
                m = mask | bit
                counts[m] = counts.get(m, 0) + mult*count
        dp[b] = counts
        for mask, count in counts.items():
            flag[mask] += count
    beta = flag[:]
    for j in range(6):
        for m in range(64):
            if m & (1 << j):
                beta[m] -= beta[m ^ (1 << j)]
    g = [0]*4
    for s in range(32):
        if not (s & (s << 1)):
            g[s.bit_count()] += beta[63 ^ s]
    return tuple(g)

samples = [gamma((4,)*k + (3,)*(4-k)) for k in range(5)]
C = [tuple(sum((-1)**(k-i)*comb(k, i)*samples[i][j] for i in range(k+1))
           for j in range(4)) for k in range(5)]
print("gamma samples, k=0..4:", samples)
print("rows multiplying e_k(n_1-3,...,n_4-3):", C)

def interpolate(n):
    z = [v-3 for v in n]
    e = [sum(prod(t) for t in combinations(z,k)) for k in range(5)]
    return tuple(sum(e[k]*C[k][j] for k in range(5)) for j in range(4))

assert gamma((3,5,11,101)) == interpolate((3,5,11,101))

R, *z = ring("z1,z2,z3,z4", ZZ)
e = [sum((prod(t, start=R.one) for t in combinations(z,k)), R.zero) for k in range(5)]
a,b,c,d = [sum((C[k][j]*e[k] for k in range(5)), R.zero) for j in range(4)]
D = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d
print("D: nonzero coefficients, negative coefficients, minimum nonzero coefficient, constant:",
      len(D), sum(v < 0 for v in D.values()), min(D.values()), D[(0,0,0,0)])

def q(row, y):
    a,b,c,d = row
    return ((a*y+b)*y+c)*y+d

points = sorted({Fraction(-p,s) for s in range(1,13) for p in range(1,401)},
                key=lambda v: (v.denominator, abs(v.numerator)))
pos = [y for y in points if all(q(row,y)>0 for row in C)]
neg = [y for y in points if all(q(row,y)<0 for row in C)]
pair = next(((u,v) for u in pos for v in neg if u<v), None)
if pair:
    print("common root separators (reverse cubic), and signed row values:")
    for y in (*pair, 0):
        print(str(y), [str(q(row,y)) for row in C])
else:
    print("No common separators on rational grid.")
```
