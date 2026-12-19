```python
import ctypes as C
import ctypes.util
import math
import time
from bisect import bisect_left
from fractions import Fraction
from itertools import permutations

import numpy as np
from sympy import prevprime

start = time.monotonic()
N, H = 257, 513
fac = [math.factorial(s) for s in range(N + 1)]
cols = [[]] + [[0] * (N + 1 - k) for k in range(1, N + 1)]
indices = np.arange(1, H + 1, dtype=np.int64)

def reciprocal(f, h, p):
    assert f[0] == 1
    v = np.empty(h, dtype=np.int64)
    v[0] = 1
    j = 1
    while j < h:
        t = min(2*j, h)
        error = np.convolve(f[:t], v[:j])[j:t] % p
        v[j:t] = -np.convolve(v[:j], error)[:t-j] % p
        j = t
    return v

M, p, primes = 1, 1 << 26, 0
while M <= fac[N]:
    p = int(prevprime(p))
    assert p > H and (H + 1)*(p - 1)**2 < 2**63
    fm = [1]
    for s in range(1, H + 1):
        fm.append(fm[-1]*s % p)
    scale = np.array([v*v % p for v in fm[:N+1]], dtype=np.int64)
    prev = np.zeros(H + 1, dtype=np.int64)
    prev[0] = 1
    cur = np.empty_like(prev)
    u = pow(fm[H], -1, p)
    for s in range(H, -1, -1):
        cur[s] = u*u % p
        u = u*s % p
    invM = pow(M, -1, p)

    for k in range(1, N + 1):
        residues = ((cur[k:N+1] - prev[k:N+1]) * scale[k:]) % p
        col = cols[k]
        for j, v in enumerate(residues.tolist()):
            old = col[j]
            col[j] = old + M * (((v - old % p)*invM) % p)
        if k == N:
            break
        h = len(cur) - 1
        i = indices[:h]
        derivative = cur[1:] * i % p
        num = np.convolve(cur[:h], derivative*i % p)[:h].copy()
        num[1:] -= np.convolve(derivative[:-1], derivative[:-1])[:h-1]
        num %= p
        nxt = num if k == 1 else np.convolve(num, reciprocal(prev, h, p))[:h] % p
        prev, cur = cur, nxt
    M *= p
    primes += 1
    if primes % 20 == 0:
        print("CRT primes", primes, "elapsed", round(time.monotonic()-start, 1), flush=True)

A = [[1]] + [[0] + [cols[k][s-k] for k in range(1, s+1)] for s in range(1, N+1)]
assert all(sum(a) == fac[s] for s, a in enumerate(A))
for s in range(2, N+1):
    assert A[s][1] == A[s][s] == 1 and A[s][s-1] == (s-1)**2
    assert A[s][2] == math.comb(2*s, s)//(s+1) - 1
for s in range(1, 9):
    counts = [0]*(s+1)
    for perm in permutations(range(s)):
        tails = []
        for v in perm:
            j = bisect_left(tails, v)
            if j == len(tails):
                tails.append(v)
            else:
                tails[j] = v
        counts[len(tails)] += 1
    assert counts == A[s]
print("Exact rows ready:", primes, "primes;", M.bit_length(), "modulus bits;",
      round(time.monotonic()-start, 1), "seconds", flush=True)

# Carry-free Kronecker products. GMP is an acceleration only.
lib = ctypes.util.find_library("gmp")
if lib:
    gmp = C.CDLL(lib)
    class Z(C.Structure):
        _fields_ = [("alloc", C.c_int), ("size", C.c_int), ("limbs", C.c_void_p)]
    PZ = C.POINTER(Z)
    def bind(name, args, restype=None):
        f = getattr(gmp, "__gmpz_" + name)
        f.argtypes, f.restype = args, restype
        return f
    init = bind("init", [PZ])
    clear = bind("clear", [PZ])
    imp = bind("import", [PZ, C.c_size_t, C.c_int, C.c_size_t, C.c_int, C.c_size_t, C.c_void_p])
    mul = bind("mul", [PZ, PZ, PZ])
    exp = bind("export", [C.c_void_p, C.POINTER(C.c_size_t), C.c_int, C.c_size_t,
                          C.c_int, C.c_size_t, PZ], C.c_void_p)
    za, zb, zc = Z(), Z(), Z()
    for z in (za, zb, zc):
        init(C.byref(z))
    def packed_product(a, b, size):
        imp(C.byref(za), len(a)//8, -1, 8, -1, 0, a)
        imp(C.byref(zb), len(b)//8, -1, 8, -1, 0, b)
        mul(C.byref(zc), C.byref(za), C.byref(zb))
        out = C.create_string_buffer(size)
        exp(out, None, -1, 8, -1, 0, C.byref(zc))
        return out.raw
else:
    def packed_product(a, b, size):
        return (int.from_bytes(a, "little") * int.from_bytes(b, "little")).to_bytes(size, "little")

def coeff(a, b, d):
    return sum(A[a][i]*A[b][d-i] for i in range(max(0, d-b), min(d, a)+1))

# Store an exact incumbent and a rounded-up filter; the filter cannot reject
# a strict improvement. Track positive margins separately from equalities.
class Minimum:
    def __init__(self):
        self.loc, self.num, self.den, self.upper = None, 0, 1, 0
    def consider(self, m, n, d, D, R):
        v = n*D
        if self.loc is not None:
            if (v << 24) >= self.upper*R or v*self.den >= self.num*R:
                return
        self.loc, self.num, self.den = (m,n,d), v, R
        self.upper = ((v << 24) + R-1)//R
    def show(self, label):
        if self.loc is None:
            return
        m,n,d = self.loc
        L, R = coeff(m-1,n+1,d), coeff(m,n,d)
        assert self.num == n*(L-R) and self.den == R
        print(label, self.loc, "floor(10^12 nD/R)", 10**12*self.num//R,
              "exact", Fraction(self.num,R), flush=True)

whole, fresh, fresh_even, fresh_odd = [Minimum() for _ in range(4)]
tested = equal = interior_equal = fresh2 = fresh7 = fresh_equal = pairs = 0
w_old, cache = 0, {}
for S in range(2, 513):
    lo = max(1, S-256)
    # This most unbalanced pair maximizes the factorial product on this chain.
    bound = fac[lo-1]*fac[S-lo+1]
    w = 8*((bound.bit_length()+63)//64)
    if w != w_old:
        cache.clear()
        w_old = w
    def pack(s):
        if s not in cache:
            cache[s] = b"".join(v.to_bytes(w, "little") for v in A[s])
        return cache[s]
    def product(a, b):
        raw = packed_product(pack(a), pack(b), (S+1)*w)
        return [int.from_bytes(raw[i:i+w], "little") for i in range(0, len(raw), w)]

    L = product(lo-1, S-lo+1)
    for m in range(lo, S//2+1):
        n = S-m
        R = product(m, n)
        pairs += 1
        assert L[0] == R[0] == R[1] == 0 and L[1] == int(m == 1)
        assert L[S] == R[S] == 1
        if m >= 2:
            assert L[2] == R[2] == 1 and L[S-1]-R[S-1] == 2*(n-m+1)
        tested += S-1
        for d in range(2, S+1):
            r = R[d]
            D = L[d]-r
            if D < 0:
                ll, rr = coeff(m-1,n+1,d), coeff(m,n,d)
                assert (ll,rr) == (L[d],r)
                print("NEGATIVE", (m,n,d), "L", ll, "R", rr, "D", ll-rr, flush=True)
                raise SystemExit
            in_band = d >= 66 and S-d >= 33
            if in_band and m >= 2:
                fresh2 += 1
                if m >= 7:
                    fresh7 += 1
                    fresh_equal += D == 0
                    fresh.consider(m,n,d,D,r)
                    (fresh_odd if d%2 else fresh_even).consider(m,n,d,D,r)
            if D:
                whole.consider(m,n,d,D,r)
            else:
                equal += 1
                interior_equal += 2 < d < S
        L = R
    if S % 128 == 0:
        print("Through S =", S, "triples", tested, "elapsed",
              round(time.monotonic()-start, 1), flush=True)

if lib:
    for z in (za, zb, zc):
        clear(C.byref(z))
print("pairs", pairs, "triples with R>0", tested, "equalities", equal,
      "interior equalities", interior_equal, "negative", 0)
print("d>=66, r>=33: triples for m>=2", fresh2, "for m>=7", fresh7,
      "equalities for m>=7", fresh_equal)
whole.show("Minimum strictly positive nD/R over the whole search")
fresh.show("Minimum nD/R in the remaining region")
fresh_even.show("Remaining region, even degrees")
fresh_odd.show("Remaining region, odd degrees")
```
