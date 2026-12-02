```python
from math import comb, factorial
from decimal import Decimal, localcontext, Inexact, Rounded
from hashlib import sha256

n, k, depth = 333, 79, 16
lo, hi = k-depth, k+depth
mod = 1_000_000_007
choose2 = [[comb(j, m)**2 for m in range(j+1)] for j in range(n+1)]

def cumulative(N, ell):
    # D_j = 4^j (j!)^2 a_j in Bornemann (35); U_j counts LIS <= ell.
    if ell >= N:
        return factorial(N)
    d = [0]*(N+1)
    d[ell+1] = ell+1
    u = [factorial(j) for j in range(ell+1)]
    for j in range(ell+1, N+1):
        c = choose2[j]
        if j > ell+1:
            v = 2*sum(m*(3*(j-m)-2)*c[m]*d[m]*d[j-m]
                      for m in range(ell+1, j-ell))
            v -= 2*(2*j-3)*j*j*d[j-1]
            d[j], rem = divmod(v, j*((j-1)**2-ell**2))
            assert rem == 0
        v = j*j*u[-1] - sum(c[m]*d[m]*u[j-m] for m in range(ell+1, j+1))
        z, rem = divmod(v, j)
        assert rem == 0 and z > 0
        u.append(z)
    return u[N]

assert [cumulative(6, ell) for ell in range(1, 7)] == [1,132,513,694,719,720]
U = [cumulative(n, ell) for ell in range(lo-1, hi+1)]
P = [b-a for a, b in zip(U, U[1:])]
assert len(P) == 33 and min(P) > 0 and U[-1] <= factorial(n)
print("n,k,raw stencil:", n, k, (lo, hi), flush=True)
print("SHA256 of comma-separated decimal counts:",
      sha256(",".join(map(str, P)).encode("ascii")).hexdigest(), flush=True)

try:
    from gmpy2 import mpz as Integer
except ImportError:
    Integer = Decimal

with localcontext() as ctx:
    # Decimal is used only as a fast exact integer backend if GMP is unavailable.
    bound = (1 << depth)*(1+len(str(factorial(n)))) + 32
    ctx.prec = ctx.Emax = bound
    ctx.Emin = -bound
    ctx.traps[Inexact] = ctx.traps[Rounded] = True
    row = list(map(Integer, P))
    residues = [v % mod for v in P]
    left = lo
    first_three = None
    tests = 0
    print("backend:", Integer.__name__, flush=True)
    print("t  sites  floor(1e9*A*C/B^2)_at_k  L^t(P)[k]_mod_p  "
          "all_preceding_interiors_factor3", flush=True)
    for t in range(1, depth+1):
        nxt = []
        strong = True
        center_ratio = None
        for i in range(1, len(row)-1):
            a, b, c = row[i-1:i+2]
            bb, ac = b*b, a*c
            z = bb-ac
            if z <= 0:
                print("nonpositive integer site:", n, left+i, t,
                      "strictly negative:", z < 0, flush=True)
                if z < 0:
                    print("preceding A,B,C and B^2-AC:", a, b, c, z, flush=True)
                raise ArithmeticError("nonpositive stencil entry")
            strong &= bb >= 3*ac
            if left+i == k:
                scaled = 10**9*ac
                center_ratio = 0 if scaled < bb else int(scaled // bb)
            nxt.append(z)
        tests += len(nxt)
        if strong and first_three is None:
            first_three = t-1
        residues = [(b*b-a*c) % mod for a,b,c
                    in zip(residues, residues[1:], residues[2:])]
        assert [int(z % mod) for z in nxt] == residues
        left += 1
        print(t, len(nxt), center_ratio, residues[k-left], bool(strong), flush=True)
        row = nxt
    print("strictly positive exact integer entries:", tests,
          "first preceding depth with factor 3 on every tested interior:", first_three)
```
