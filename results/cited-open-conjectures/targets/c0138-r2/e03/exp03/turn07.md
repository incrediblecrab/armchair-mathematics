```python
from math import gcd, isqrt
from fractions import Fraction
from time import monotonic
import numpy as np
from sympy import integer_nthroot

# Extend the divisor-first search from d=2 to every 1 <= d <= 64.
Q, D, T = 10**8, 64, 3
start = monotonic()
ds = [d for d in range(2, D+1) if not integer_nthroot(d, 5)[1]]
# A retained object has d^3 < q^4 and p^5-d > p^5/2, hence
# d^3 p^8 < 2T q^12. In particular p < q^5. For d=u^5 the
# unique root is u < q, so omitting perfect fifth defects is exact.
cap = {d: int(integer_nthroot(2*T*Q**12//d**3, 8)[0]) for d in ds}
choices = {d: [] for d in ds}

def add_prime(d, ell, u=None):
    if gcd(ell, d) != 1:
        return
    opts = []
    t = ell
    while t <= Q:
        m = t**5
        if t == ell and u is not None and ell**2 > cap[d]:
            x = u
            if pow(x, 5, m) != d % m:
                break
        else:
            x = pow(d, pow(5, -1, m//ell*(ell-1)), m)
        if x > cap[d]:
            break
        assert pow(x, 5, m) == d % m
        if u is not None:
            assert x % (ell*ell) == u
        opts.append((t, m, x))
        t *= ell
    if opts:
        choices[d].append(opts)

sieve = bytearray(b"\1")*(isqrt(Q)+1)
sieve[:2] = bytes(2)
for r in range(2, isqrt(isqrt(Q))+1):
    if sieve[r]:
        sieve[r*r::r] = bytes((isqrt(Q)-r*r)//r+1)
small = [r for r in range(3, len(sieve), 2) if sieve[r]]
for ell in small:
    if ell > D:
        break
    if ell != 5 and ell % 5 != 1:
        for d in ds:
            add_prime(d, ell)

spf = [0, 1] + [next(j for j in range(2, d+1) if d % j == 0)
                   for d in range(2, D+1)]
coeff = np.array([0, 0, 4, 2, 3], dtype=np.int64)
invtab = {}
for d in ds:
    n = 5*d
    invtab[d] = np.array([(-pow(i,-1,n)) % n if gcd(i,n)==1 else 0
                          for i in range(n)], dtype=np.int64)

nprime = nshort = 0
for lo in range(65, Q+1, 2**20):
    n = min(2**19, (Q-lo)//2+1)
    f = bytearray(b"\1")*n
    hi = lo + 2*(n-1)
    for ell in small:
        if ell*ell > hi:
            break
        z = max(ell*ell, ((lo+ell-1)//ell)*ell)
        if not z % 2:
            z += ell
        i = (z-lo)//2
        if i < n:
            f[i::ell] = bytes((n-1-i)//ell+1)
    r = lo + 2*np.flatnonzero(np.frombuffer(f, dtype=np.uint8))
    r = r[r % 5 != 1]
    if not len(r):
        continue
    nprime += len(r)
    e = (1 + coeff[r%5]*(r-1))//5
    bits = [(e >> j) & 1 for j in reversed(range(int(e.max()).bit_length()))]
    roots = {}
    for d in range(2, D+1):
        a = spf[d]
        if a == d:
            y = np.ones_like(r)
            for bit in bits:
                y = ((y*y % r)*(1 + (d-1)*bit)) % r
        else:
            y = roots[a]*roots[d//a] % r
        roots[d] = y
        if d not in cap:
            continue
        # Compute the second base-r digit of y^5 using digit products.
        # All varying-modulus products fit in int64 since r <= 10^8.
        a1, a0 = np.divmod(y*y, r)
        b1, b0 = np.divmod(a0*a0, r)
        b1 = (b1 + 2*a0*a1) % r
        c1, c0 = np.divmod(b0*y, r)
        assert np.all(c0 == d)
        c1 = (c1 + b1*y) % r
        inv = (1 + invtab[d][r % (5*d)]*r)//(5*d)
        h = (((r-c1)*y % r)*inv) % r
        u = y + h*r
        keep = u <= cap[d]
        nshort += int(keep.sum())
        for ell, x in zip(r[keep].tolist(), u[keep].tolist()):
            add_prime(d, ell, x)

print("Q,D,T, non-fifth defects, eligible primes above D, short two-digit roots:",
      Q,D,T,len(ds),nprime,nshort,"seconds:",round(monotonic()-start,1),flush=True)

survived = eligible = 0
records = []
for d in ds:
    opts = choices[d]
    stack = [(1, 1, 0, 0)]
    while stack:
        q, m, p, idx = stack.pop()
        if q > 1:
            survived += 1
            assert pow(p,5,m) == d % m
            if p > q and d**3 < q**4 and gcd(p,d)==1:
                k = (p**5-d)//m
                if k >= 2 and not integer_nthroot(k,5)[1]:
                    eligible += 1
                    U, P = k*m, d*p*k*q
                    if T*U*U >= P**3:
                        R = Fraction(U*U,P**3)
                        assert R == Fraction(q**12,(d*p)**3*U)
                        assert gcd(p,k*q)==1 and (2*p*q-1)**5 < k*(2*q*q)**5
                        records.append((R,q,d,p,k,U,P,U*U,P**3))
        for i in range(idx, len(opts)):
            if q*opts[i][0][0] > Q:
                break
            for t, n, x in opts[i]:
                if q*t > Q:
                    break
                a = p + m*(((x-p)*pow(m,-1,n)) % n)
                if a > cap[d]:
                    break
                stack.append((q*t,m*n,a,i+1))

print("surviving (d,q) roots under global caps, eligible:", survived,eligible)
print("all R>=1/3 (R,q,d,p,k,M,P,M^2,P^3):", sorted(records,reverse=True))
print("strict hits:",sum(row[0]>1 for row in records),"seconds:",round(monotonic()-start,1))
```
