```python
from collections import Counter
from itertools import product
from math import comb, factorial, gcd
import sympy as sp

t = sp.symbols("t")
P = lambda f: sp.Poly(f, t, domain=sp.ZZ)
types = ("identity", "transposition", "3-cycle")
orders = (1, 2, 3)
fixed_dims = (4, 3, 2)
D = [P((1-t)**5), P((1-t)**3*(1-t**2)), P((1-t)**2*(1-t**3))]

# At fourth coordinate w, kS has slice h*(-Delta + [0,(1,1,1)]),
# h=(k-w)/2. Write x=c*(1,1,1)-y, y>=0, sum(y)=h, 0<=c<=h.
counts = [[], [], []]
for k in range(9):
    row = [0, 0, 0]
    for x in product(range(-k, k+1), repeat=3):
        v, m = 2*sum(x), 6*max(x)
        for n in range(2*k+1):  # n=k-w, 6c=v+n
            if 0 <= v+n <= 3*n and m <= v+n:
                row[0] += 1
                row[1] += x[0] == x[1]
                row[2] += x[0] == x[1] == x[2]
    for dst, value in zip(counts, row):
        dst.append(value)

q = []
for name, r, d, den, N in zip(types, orders, fixed_dims, D, counts):
    # Vertex averaging gives denominator dividing r. Hence (1-t^r)^(d+1)
    # times this series has degree strictly below r*(d+1).
    b = r*(d+1)
    A = P((1-t**r)**(d+1))
    H = P(sum(sum(int(A.nth(i))*N[j-i] for i in range(j+1))*t**j
              for j in range(b)))
    Q = (den*H).exquo(A)
    q.append(Q)
    print("seed:", name, "counts", N[:b], "numerator", Q.as_expr())

def quotient_generators(a):
    return [tuple(int(i == j) if i < a-1 else -1 for j in range(a-1))
            for i in range(a)]

gens = set()
for x, y, z in product(*(quotient_generators(a) for a in (3, 5, 7))):
    v = tuple(2*i*j*k for i, j, k in product(x, y, z))
    gens.update((v, tuple(-w for w in v)))
basis = {tuple(2*int(i == j) for j in range(48)) for i in range(48)}
assert basis <= gens and max(abs(c) for v in gens for c in v) == 2
assert all(tuple((v[i]+v[(i+24)%48])//2 for i in range(48))
           == tuple(sp.Rational(v[i]+v[(i+24)%48], 2) for i in range(48))
           for v in gens)
print("R: signed generators", len(gens), "contains twice the basis;",
      "normalized volume at least", 4**48)

# Eigenvalues recorded by exponents modulo 210; group them into cyclotomics.
dims = Counter()
at_z = []
for s, exps in enumerate(((0, 0), (0, 105), (70, 140))):
    for a in range(35):
        spec = Counter((u + 42*a*i + 30*a*j) % 210
                       for u, i, j in product(exps, range(1,5), range(1,7)))
        f = spec[0]
        assert f == ((48, 24, 0)[s] if a == 0 else 0)
        dims[f] += (1, 3, 2)[s]
        if f == 24:
            assert spec[105] == 24  # determinant has (1-t^2)^24
        if a == 1:
            by_order = Counter()
            for u, m in spec.items():
                by_order[210//gcd(u,210)] += m
            factors = {}
            det1 = 1
            for n, m in sorted(by_order.items()):
                mult, rem = divmod(m, int(sp.totient(n)))
                assert rem == 0 and n > 1
                factors[n] = mult
                det1 *= int(sp.cyclotomic_poly(n,t).subs(t,1))**mult
            value = det1 * int(q[s].eval(1))
            at_z.append(value)
            print("(s,z):", types[s], "cyclotomic multiplicities", factors,
                  "det(I-x|W)", det1, "volume character", value)
print("group elements by transverse fixed dimension:", dict(sorted(dims.items())))
sign_sum = at_z[0] - 3*at_z[1] + 2*at_z[2]
assert sign_sum == -6
print("sign multiplicity required on the z-fixed subset:", sign_sum//6)

# Leading L^48 character coefficients, up to the common factor vol(R).
H = [int(q[0].nth(i)) for i in range(5)]
for b in range(5, 53):
    H = [j*(H[j] if j < len(H) else 0)
         + (b+1-j)*(H[j-1] if j else 0) for j in range(len(H)+1)]
assert H[0] == 0 and len(H) == 53 and min(H[1:]) > 0
assert sum(H) == 18*factorial(52)//factorial(4)
print("leading numerator: positive degrees 1..52; first, last, minimum, sum:",
      H[1], H[-1], min(H[1:]), sum(H))

# A single exact lower bound for every irreducible in every positive degree.
# Basis cross-polytope gives 48!*vol(R)>=4^48; group order is 210.
# Sample bound uses det coefficient l1 norm <=2^53, character modulus <=2.
B = 2**54 * 107**4 * 10389**48
L = 2**1024
A48 = (4**48 * min(H[1:]) + 209)//210
lower = A48*comb(L-1,48) - B*sum(2**j*comb(L-1,j) for j in range(48))
assert B < 2**800
assert comb(L-1,48) > 48*2**848*comb(L-1,47)
assert lower > 0
print("sample bound bit length:", B.bit_length(),
      "minimum certified 48th forward difference:", A48,
      "uniform multiplicity lower bound positive, bit length:", lower.bit_length())
```
