```python
from math import comb, gcd, factorial, prod
from hashlib import sha256
import sympy as sp

a = 10**20
m = 5256*a
cycles = [(1, 1, 1), (2, 1), (3,)]
orders = [1, 5, 7, 35]
q = [[1, 4, 8, 4, 1], [1, 2, 6, 2, 1], [1, 1, 2, 1, 1]]
h = [1, 11, 66, 286, 1001, 2996, 7896, 18631, 39671, 76046, 128726,
     185206, 212926, 185206, 128726, 76046, 39671, 18631, 7896, 2996,
     1001, 286, 66, 11, 1]

def L(k):
    return sum(v*comb(k+24-i, 24) for i, v in enumerate(h))

def mul(f, g):
    out = [0]*(len(f)+len(g)-1)
    for i, x in enumerate(f):
        for j, y in enumerate(g):
            out[i+j] += x*y
    return out

t = sp.symbols("t")
def coeffs(expr):
    return list(map(int, reversed(sp.Poly(expr, t).all_coeffs())))

trace = {}
Lk = [L(m*k) for k in range(77)]
for s, cyc in enumerate(cycles):
    c = len(cyc)
    det = [1, -1]
    for ell in cyc:
        det = mul(det, coeffs((1-t**ell)**24))
    # L(mk)^c has degree 24c in k. The determinant has a zero
    # of order 24c+1 at 1, so the numerator has degree at most 72.
    counts = [v**c for v in Lk]
    f = [sum(det[r]*counts[k-r] for r in range(min(k+1,len(det))))
         for k in range(len(counts))]
    assert f[73:] == [0]*4
    trace[s,1] = mul(q[s], f[:73])
    vol = sum(q[s]) * prod(ell**24 for ell in cyc) * factorial(24*c)
    num = vol * (sum(h)*m**24)**c
    assert num == sum(trace[s,1]) * factorial(24)**c
    for n in orders[1:]:
        # Eigenvalues of z on one tensor copy are all primitive 35th roots.
        # Each cycle length is prime to n, hence no nonzero vector is fixed.
        f = [1]
        for ell in cyc:
            base = coeffs(sp.cyclotomic_poly(n, t).subs(t, t**ell))
            for _ in range(24//int(sp.totient(n))):
                f = mul(f, base)
        trace[s,n] = mul(q[s], f)
        assert len(trace[s,n]) == 77
        assert sum(trace[s,n]) == sum(q[s]) * int(sp.cyclotomic_poly(n,t).subs(t,1))**(24*c//int(sp.totient(n)))

# Exact Fourier inversion, summing over the elements of each central order.
mu = {1:1, 5:-1, 7:-1, 35:1}
def ram(n, b):
    return sum(d*mu[n//d] for d in orders if gcd(n,b)%d == 0)
chars = {"triv":(1,1,1), "sign":(1,-1,1), "std":(2,0,-1)}
mult = {}
digest = sha256()
for ir, vals in chars.items():
    for b in range(35):
        for i in range(77):
            v = sum(size*x*ram(n,b)*trace[s,n][i]
                    for s,(size,x) in enumerate(zip((1,3,2),vals))
                    for n in orders)
            assert v%210 == 0
            mult[i,ir,b] = v//210
            digest.update(f"{ir},{b},{i}:{v//210}\n".encode())
assert all(mult[0,ir,b] == int(ir == "triv" and b == 0)
           for ir in chars for b in range(35))
lo = min(v for (i,ir,b),v in mult.items() if i)
winners = [(i,ir,b) for (i,ir,b),v in mult.items() if i and v==lo]
print("Positive multiplicities in degrees 1..76:",
      sum(v>0 for (i,ir,b),v in mult.items() if i), "of", 76*105)
print("Minimum attained at (degree, S3 irrep, cyclic exponent):", winners)
print("Minimum equals binom(L(m-1),3)/35:", 35*lo == comb(L(m-1),3),
      "; digits:",len(str(lo)))
print("Multiplicity table SHA-256:",digest.hexdigest())

U = 18 * 2**73 * (153*m)**48
actual = max(abs(v) for key, f in trace.items() if key != (0,1) for v in f)
print("Exact domination checks (all positive degrees):",
      min(trace[0,1][1:]) >= a**72, actual <= U, 209*U < a**72)
print("Decimal digits of true max off-identity coefficient, 209*U, a^72:",
      len(str(actual)), len(str(209*U)), len(str(a**72)))
for n in orders[1:]:
    print("Central order",n,"volume traces by S3 class:",[sum(trace[s,n]) for s in range(3)])
row = [sum(trace[s,35]) for s in range(3)]
print("Sign multiplicity forced on generator-fixed set:",
      sp.Rational(row[0]-3*row[1]+2*row[2], 6))
```
