```python
from collections import Counter
from functools import lru_cache
from time import monotonic
import numpy as np
import sympy as S

start = monotonic()
x = S.symbols("x")

@lru_cache(None)
def phi(n):
    return S.Poly(S.cyclotomic_poly(n, x, polys=True), x, domain=S.ZZ)

def bits(f):
    return sum((int(c) & 1) << i for i, c in enumerate(reversed(f.all_coeffs())))

def rem2(a, b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a

R = {r: tuple(sorted(S.factorint(r))) for r in range(3, 1501, 2)
     if not S.isprime(r) and S.mobius(r) != 0 and S.totient(r) <= 480}
D = max(int(S.totient(r)) // 2 for r in R)
# phi(j)^2 >= j/2, by the prime-power product formula.
orders = [j for j, d in enumerate(S.sieve.totientrange(1, 2*D*D + 1), 1) if d <= D]
cyclos = [(j, phi(j), bits(phi(j))) for j in orders]
base = {}
for r in R:
    a = list(map(int, (phi(r) + phi(2*r)).all_coeffs()))
    assert not any(a[1::2]) and all(c % 2 == 0 for c in a)
    E = S.Poly.from_list([c//2 for c in a[::2]], x, domain=S.ZZ)
    h, indices, mask = E, [], bits(E)
    for j, f, b in cyclos:
        if f.degree() > h.degree() or rem2(mask, b):
            continue
        while h.degree() >= f.degree():
            q, v = h.div(f, auto=False)
            if not v.is_zero:
                break
            h = q
            indices.append(j)
        mask = bits(h)
    check = h
    for j in indices:
        check *= phi(j)
    assert check == E and h.LC() == 1 and abs(h.TC()) == 1
    base[r] = (tuple(map(int, h.all_coeffs())), tuple(indices))

print("bases, constant residuals, bases with stripping, max cyclotomic order checked:",
      len(R), [r for r,(h,C) in base.items() if len(h)==1],
      sum(bool(C) for h,C in base.values()), max(orders), flush=True)

@lru_cache(None)
def good_prime(r, ell):
    # For odd ell, disc(h(x^2)) is nonzero iff h(0) != 0 and gcd(h,h') = 1.
    h = base[r][0]
    A = [c % ell for c in reversed(h)]
    B = [i*A[i] % ell for i in range(1, len(A))]
    while B and B[-1] == 0:
        B.pop()
    while B:
        inv = pow(B[-1], -1, ell)
        while len(A) >= len(B):
            shift = len(A) - len(B)
            c = A[-1] * inv % ell
            for i, b in enumerate(B):
                A[shift+i] = (A[shift+i] - c*b) % ell
            while A and A[-1] == 0:
                A.pop()
        A, B = B, A
    return len(A) == 1 and h[-1] % ell != 0

def witness(r, p, ell):
    h = base[r][0]
    # Since p is odd, a and -a have the same p-th-power status.
    for lo in range(2, (ell+1)//2, 4096):
        a = np.arange(lo, min(lo+4096, (ell+1)//2), dtype=np.int64)
        y = a*a % ell
        v = np.ones_like(y)
        for c in h[1:]:
            v = (v*y + c) % ell
        for t in a[v == 0]:
            t = int(t)
            z = pow(t, (ell-1)//p, ell)
            if z != 1:
                if not good_prime(r, ell):
                    return None
                assert sum(c*pow(t, 2*i, ell) for i,c in enumerate(reversed(h))) % ell == 0
                return ell, t, z
    return None

jobs = sorted(((r,p) for r in R if len(base[r][0]) > 1 for p in R[r]),
              key=lambda rp: (rp[1],rp[0]))
W = {}
for p in sorted({p for r,p in jobs}):
    primes = [ell for ell in range(2*p+1, 100001, 2*p) if S.isprime(ell)][:60]
    for r, pp in jobs:
        if pp != p or monotonic()-start > 255:
            continue
        for ell in primes:
            w = witness(r,p,ell)
            if w:
                W[r,p] = w
                break
            if monotonic()-start > 255:
                break

print("eligible lifts, certified lifts:", len(jobs), len(W))
print("certified counts by p:", sorted(Counter(p for r,p in W).items()))
print("unfinished (r,p):", [rp for rp in jobs if rp not in W])
if W:
    hardest = max(W, key=lambda rp: W[rp][0])
    stripped = next((rp for rp in W if base[rp[0]][1]), hardest)
    for r,p in dict.fromkeys([next(iter(W)), stripped, hardest, max(W)]):
        h,C = base[r]
        print("r,p; orders stripped from E; deg(g); ell,a,a^((ell-1)/p):",
              (r,p), C, 2*(len(h)-1), W[r,p])
        if len(h) <= 20:
            print("h descending, g(x)=h(x^2):", h)
print("elapsed seconds:", round(monotonic()-start,1))
```
