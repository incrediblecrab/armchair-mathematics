```python
from functools import cache
from math import comb
from collections import defaultdict
import sympy as sp

q, s = sp.symbols("q s")
Q, S = [sp.Poly(v, q, s, domain=sp.ZZ) for v in (q, s)]
one, zero = Q**0, 0*Q

@cache
def gaussian(n, k, v):
    if k < 0 or k > n:
        return zero
    if k == 0 or k == n:
        return one
    return gaussian(n-1, k-1, v) + (Q, S)[v]**k * gaussian(n-1, k, v)

@cache
def flags(a, b, mask):
    if not mask:
        return one
    r = mask.bit_length()
    rest = mask ^ (1 << (r-1))
    return sum((gaussian(a, i, 0) * gaussian(b, r-i, 1) * flags(i, r-i, rest)
                for i in range(max(0, r-b), min(r, a)+1)), zero)

h = [flags(4, 4, m) for m in range(64)]
for k in range(6):
    for m in range(64):
        if m & (1 << k):
            h[m] -= h[m ^ (1 << k)]
g = [sum((h[63 ^ m] for m in range(32)
          if not (m & (m << 1)) and m.bit_count() == k), zero)
     for k in range(4)]
assert all(p == sp.Poly.from_dict({(j,i): c for (i,j),c in p.terms()}, (q,s))
           for p in g)
assert all(max(p.degree_list()) <= 6 for p in g)
a, b, c, d = g
D = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def val(p, u, v):
    return sum(int(z)*u**i*v**j for (i,j), z in p.terms())

def slice_poly(p):
    terms = defaultdict(int)
    for (i,j), z in p.terms():
        terms[(i+2*j,)] += z
    return sp.Poly.from_dict(dict(terms), (q,), domain=sp.ZZ)

def slice_test(label, p):
    f = slice_poly(p)
    coeffs = f.shift(2).all_coeffs()
    print(label, "degree", f.degree(), "value at 2", f.eval(2),
          "leading", f.LC(), "min shifted coefficient", min(coeffs))
    if f.eval(2) > 0 and min(coeffs) >= 0:
        print("  no roots or negative intervals on [2,infinity)")
    else:
        print("  root intervals on [2,infinity):",
              f.intervals(inf=2, eps=sp.Rational(1, 100000)))

print("s=q^2:")
slice_test("discriminant", D)
slice_test("cubic coefficient", d)
sample = [val(p, 2, 4) for p in g]
print("Gamma(2,4), ascending:", sample)
print("H*(2,4), ascending:",
      [sum(sample[k]*comb(6-2*k, j-k)
           for k in range(4) if 0 <= j-k <= 6-2*k) for j in range(7)])

def shifted(p):
    # q=2+u, s=2+v
    out = defaultdict(int)
    for (i,j), z in p.terms():
        z = int(z)
        for k in range(i+1):
            t = z * comb(i,k) * 2**(i-k)
            for l in range(j+1):
                out[k,l] += t * comb(j,l) * 2**(j-l)
    return {ij:z for ij,z in out.items() if z}

def ordered(t):
    # Substitute u+v for v in the already shifted polynomial.
    out = defaultdict(int)
    for (i,j), z in t.items():
        for l in range(j+1):
            out[i+j-l,l] += z * comb(j,l)
    return {ij:z for ij,z in out.items() if z}

def sign_info(t):
    return (len(t), sum(v<0 for v in t.values()), min(t.values()), t.get((0,0),0))

print("independent parameters: (nonzero terms, negative terms, minimum nonzero coefficient, constant)")
for label,p in [("Delta", D)] + [(f"g{k}", p) for k,p in enumerate(g)]:
    t = shifted(p)
    print(label, "bidegree", p.degree_list(), "shifted quadrant", sign_info(t))
    if min(t.values()) < 0:
        print("  ordered half-quadrant", sign_info(ordered(t)))

# Independent evaluation of -bar((chi^rev)^sgn)^(-1) at seven points.
types = sorted(((i,j) for i in range(5) for j in range(5) if i+j<=6), key=sum) + [(4,4)]
n = len(types)
rank = [sum(t) for t in types[:-1]] + [7]
Z = [[val(gaussian(a,i,0)*gaussian(b,j,1),2,4) for a,b in types] for i,j in types]
M = [[int(i==j) for j in range(n)] for i in range(n)]
for j in range(n):
    for i in range(j):
        M[i][j] = -sum(M[i][k]*Z[k][j] for k in range(i,j))
for x in (0,2,3,4,5,6,7):
    H = [1] + [0]*(n-1)
    for j in range(1,n):
        for i in range(j):
            K = (-1)**(rank[j]-rank[i]) * sum(
                M[i][k]*Z[k][j]*x**(rank[k]-rank[i]) for k in range(i,j+1))
            assert K % (x-1) == 0
            H[j] += H[i]*(K//(x-1))
    assert H[-1] == sum(v*x**k*(1+x)**(6-2*k) for k,v in enumerate(sample))
print("Definition-level check at (2,4): all seven exact evaluations agree.")
```
