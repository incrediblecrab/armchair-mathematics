```python
from itertools import product
from math import comb, prod
import sympy as sp

t = sp.symbols("t")
perms = [(0, 1, 2), (1, 0, 2), (1, 2, 0)]
cycles = [(1, 1, 1), (2, 1), (3,)]
sizes = (1, 3, 2)
irreps = [(1, 1, 1), (1, -1, 1), (2, 0, -1)]  # trivial, sign, standard

def integral_poly(f):
    return sp.Poly(sp.cancel(f), t, domain=sp.ZZ)

def s3_split(values):
    return [integral_poly(sum(sp.Rational(s*c, 6)*v
                              for s, c, v in zip(sizes, row, values)))
            for row in irreps]

def q_fixed(k, perm):
    # Example 9.1: base = -conv(e1,e2,e3) + [0,1]*(1,1,1), apex x=0.
    # At w=k-m the slice is (m/2)*base. Write x=v*(1,1,1)-a,
    # with a_i>=0, sum(a)=m/2 and 0<=v<=m/2. Then 6v=2*sum(x)+m.
    count = 0
    for m in range(2*k + 1):
        radius = m // 2
        for x in product(range(-radius, radius+1), repeat=3):
            b = 2*sum(x) + m
            if (0 <= b <= 3*m and 6*max(x) <= b
                    and all(x[i] == x[perm[i]] for i in range(3))):
                count += 1
    return count

A = []
for perm, cyc in zip(perms, cycles):
    r, p = max(cyc), len(cyc) + 2
    # Q^g is the projection by cyclic averaging: denominator divides r,
    # dimension p-1. Thus (1-t^r)^p Ehr(Q^g) has degree strictly below r*p.
    counts = [q_fixed(k, perm) for k in range(r*p)]
    H = sum(t**k * sum((-1)**i * comb(p, i) * counts[k-r*i]
                       for i in range(k//r + 1)) for k in range(r*p))
    det = (1-t)**2 * prod(1-t**d for d in cyc)
    A.append(integral_poly(H*det/(1-t**r)**p).as_expr())
    print("Q cycle type", cyc, "fixed counts", counts, "numerator", A[-1])
print("Q multiplicity polynomials:", [p.as_expr() for p in s3_split(A)])

# Enumerate all lattice points of [0,2)^10 in the two-block even-sum lattice.
even = [u for u in range(32) if u.bit_count() % 2 == 0]
def rotate(u, a):
    return ((u << a) | (u >> (5-a))) & 31

B = {}
for swap, a in product(range(2), range(5)):
    counts = [0]*5
    for u, v in product(even, repeat=2):
        x, y = rotate(u, a), rotate(v, a)
        if swap:
            x, y = y, x
        if (x, y) == (u, v):
            counts[(u.bit_count() + v.bit_count())//2] += 1
    B[swap, a] = sum(n*t**i for i, n in enumerate(counts))
    print("R swap,rotation", (swap, a), "graded fixed counts", counts)

# The join has product cone, summed height and block-diagonal determinant.
F = {(c, a): A[c]*B[int(c == 1), a] for c, a in product(range(3), range(5))}
assert all(F[c, a] == F[c, 1] for c in range(3) for a in range(1, 5))

# Exact C5 Fourier inversion: the sum of a nontrivial character over the
# four nonidentity elements is -1. Thus one column covers each such character.
components = []
for weight in (4, -1):
    components.append(s3_split([(F[c, 0] + weight*F[c, 1])/5 for c in range(3)]))
degree = max(p.degree() for col in components for p in col)
print("degree | trivial C5: (triv,sign,std) | each nontrivial C5: (triv,sign,std)")
for k in range(degree + 1):
    row = [tuple(p.nth(k) for p in col) for col in components]
    print(k, *row)
    assert all(n >= 0 for triple in row for n in triple)

v = [sp.sympify(F[c, 1]).subs(t, 1) for c in range(3)]
print("volume at (e,z), ((12),z), ((123),z):", v)
print("sign multiplicity required in the S3-set X^z:", (v[0]-3*v[1]+2*v[2])/6)
```
