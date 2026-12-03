```python
from math import factorial
from time import monotonic
from ctypes.util import find_library
from importlib.util import find_spec
import numpy as np
from sympy import prevprime

N = 341
ns = list(range(325, N + 1))
facts = {n: factorial(n) for n in ns}
rows = {n: [0] * (n + 1) for n in ns}
start = monotonic()
print("arithmetic backends:", {s: bool(find_spec(s)) for s in ("flint", "gmpy2")},
      {s: find_library(s) for s in ("flint", "gmp", "gmpxx", "ntl")}, flush=True)

def residues(p):
    # All convolutions sum at most N+1 nonnegative products before reduction.
    assert (N + 1) * (p - 1)**2 < 2**63
    def mul(a, b, m):
        return np.convolve(a[:m], b[:m])[:m] % p
    def reciprocal(a, m):
        b = np.ones(1, dtype=np.int64)
        while len(b) < m:
            z = min(2 * len(b), m)
            d = (-mul(a, b, z)) % p
            d[0] = (2 + d[0]) % p
            b = mul(b, d, z)
        return b

    invfact = np.ones(N + 1, dtype=np.int64)
    for i in range(1, N + 1):
        invfact[i] = int(invfact[i-1]) * pow(i, -1, p) % p
    I0 = invfact * invfact % p
    q = mul(invfact[:-1] * invfact[1:] % p, reciprocal(I0, N), N)
    oldq = np.zeros(N, dtype=np.int64)
    oldq[0] = 1
    F = np.zeros(N + 1, dtype=np.int64)
    F[0] = 1
    h = I0[1:].copy()
    out = {n: [0] * (n + 1) for n in ns}
    for k in range(1, N + 1):
        m = N - k + 1
        # F is F_{k-1}; h=(F_k/F_{k-1}-1)/t^k.
        diff = mul(F, h, m)
        for n in ns:
            if k <= n:
                out[n][k] = int(diff[n-k]) * int(pow(int(invfact[n]), -2, p)) % p
        F[k:] = (F[k:] + diff) % p
        if k == N:
            break
        # Bessel Toeplitz (Toda) reflection recurrence:
        # H_{k+1}=H_k(1-t^k q_k^2), H_k=F_k/F_{k-1};
        # t*q_{k+1}=k*q_k/(1-t^k q_k^2)-q_{k-1}.
        a = mul(q, q, m)
        hnext = (h - a) % p
        qq = q.copy()
        if k < m:
            hnext[k:] = (hnext[k:] - mul(h, a, m-k)) % p
            shift, power = k, a
            while shift < m:
                qq[shift:] = (qq[shift:] + mul(qq, power, m-shift)) % p
                shift *= 2
                if shift < m:
                    power = mul(power, power, m-shift)
        assert hnext[0] == 0 and (k * int(qq[0]) - int(oldq[0])) % p == 0
        oldq, q = q, ((k * qq - oldq[:m]) % p)[1:]
        h = hnext[1:]
    assert np.array_equal(F, invfact)
    return out

mod, p, num = 1, 100000000, 0
while mod <= facts[N]:
    p = int(prevprime(p))
    rr = residues(p)
    inv = pow(mod, -1, p)
    for n in ns:
        for i in range(1, n + 1):
            x = rows[n][i]
            rows[n][i] = x + mod * (((rr[n][i] - x) * inv) % p)
    mod *= p
    num += 1
print("CRT:", num, "primes;", mod.bit_length(), "bits;", round(monotonic()-start, 2), "s", flush=True)

Q = 1 << 256
def ceildiv(x, y):
    return -(-x // y)

def step(lo, hi):
    # Fixed-point bounds for T=1/R. Endpoints have T=0.
    assert max(hi) < Q
    l, h = [0], [0]
    for i in range(1, len(lo)-1):
        l.append(lo[i]**2 * (Q-hi[i-1]) * (Q-hi[i+1]) // (Q*(Q-lo[i])**2))
        h.append(ceildiv(hi[i]**2 * (Q-lo[i-1]) * (Q-lo[i+1]), Q*(Q-hi[i])**2))
    return l+[0], h+[0]

for n in ns:
    a = rows[n][1:]
    assert sum(a) == facts[n] and min(a) > 0 and a[0] == a[-1] == 1
    xy = [(Q*a[i-1]*a[i+1], a[i]**2) for i in range(1,n-1)]
    lo = [0]+[v//w for v,w in xy]+[0]
    hi = [0]+[ceildiv(v,w) for v,w in xy]+[0]
    d83 = d3 = None
    for j in range(8):
        assert max(hi) < Q
        if 8*max(hi) <= 3*Q and d83 is None:
            d83 = j
        if 3*max(hi) <= Q and d3 is None:
            d3 = j
        if j == 6:
            i = hi.index(max(hi))
            floor = 10**12*Q//max(hi)
            assert floor == 10**12*Q//max(lo)
            assert all(i == z or hi[z] < lo[i] for z in range(n))
            summary = (i+1, floor)
        if n == 341 and j in (6,7):
            v = 10**12*Q//hi[201]
            assert v == 10**12*Q//lo[201]
            assert v == {6:2995243083151, 7:8971121593163}[j]
        if j < 7:
            lo,hi = step(lo,hi)
    print("n, first whole-row 8/3 and 3 depths, depth-6 argmin and floor(10^12 R):",
          n, d83, d3, *summary)
```
