```python
import ctypes as C
import ctypes.util
import math
import sys
import time
import numpy as np
from sympy import nextprime

# Kronecker convolution: one GMP limb per coefficient. The bound checked
# below excludes limb carries, so no floating-point FFT or rounding is used.
gmp = C.CDLL(ctypes.util.find_library("gmp"))
mul = gmp.__gmpn_mul
mul.argtypes = [C.c_void_p, C.c_void_p, C.c_long, C.c_void_p, C.c_long]
mul.restype = C.c_ulong
sqr = gmp.__gmpn_sqr
sqr.argtypes = [C.c_void_p, C.c_void_p, C.c_long]
sqr.restype = None
assert C.c_int.in_dll(gmp, "__gmp_bits_per_limb").value == 64
assert sys.byteorder == "little"
U = np.uint64

def conv(a, b, length):
    square = a is b
    a, b = a[:length], b[:length]
    if len(a) < len(b):
        a, b = b, a
    z = np.empty(len(a) + len(b), dtype=U)
    if square:
        sqr(z.ctypes.data, a.ctypes.data, len(a))
    else:
        mul(z.ctypes.data, a.ctypes.data, len(a), b.ctypes.data, len(b))
    return z[:length]

def reciprocal(a, length, p):
    assert a[0] == 1
    b = np.ones(1, dtype=U)
    while len(b) < length:
        h = len(b)
        l = min(2*h, length)
        e = conv(a[:l], b, l)[h:l] % p
        correction = conv(b, e, l-h) % p
        b = np.concatenate((b, (p - correction) % p))
    return b

def bounded_counts(n, K):
    # F_k(t)=U_k(sqrt(t)). Radial Toda for the Bessel determinants:
    # t F_{k+1}F_{k-1}=F_k theta^2 F_k-(theta F_k)^2, theta=t*d/dt.
    d = n + K - 1
    I = np.arange(d+1, dtype=U)
    factorial = math.factorial(n)
    M, crt, p0, primes = 1, [0]*(K+1), 2**25, 0
    start = time.monotonic()
    while M <= factorial:
        p0 = int(nextprime(p0))
        assert p0 > d and 2*(d+1)*p0*p0 < 2**64
        p = U(p0)
        offset = U((d+1)*p0*p0)
        facmod = factorial % p0
        scale = facmod**2 % p0
        h = pow(math.factorial(d) % p0, -1, p0)
        f = np.empty(d+1, dtype=U)
        for i in range(d, -1, -1):
            f[i] = h*h % p0
            h = h*i % p0
        oldinv = np.ones(1, dtype=U)
        lift = pow(M % p0, -1, p0)
        for k in range(1, K+1):
            u = int(f[n])*scale % p0
            crt[k] += M * (((u-crt[k]) % p0)*lift % p0)
            if k == K:
                break
            idx = I[:len(f)]
            tf = idx*f % p
            ttf = idx*tf % p
            y = ((conv(f, ttf, len(f))[1:] + offset
                  - conv(tf, tf, len(f))[1:]) % p)
            g = y if k == 1 else conv(y, oldinv, len(y)) % p
            if k+1 < K:
                oldinv = reciprocal(f, len(g)-1, p)
            f = g
        M *= p0
        primes += 1
    assert crt[1] == 1
    assert crt[2] == math.comb(2*n, n)//(n+1)
    assert all(0 <= x < y <= factorial for x, y in zip(crt, crt[1:]))
    print("Gessel CRT:", n, K, primes, "primes;", M.bit_length(),
          "modulus bits;", round(time.monotonic()-start, 1), "seconds", flush=True)
    return [b-a for a, b in zip(crt, crt[1:])]

assert bounded_counts(10, 10) == [1,16795,569794,1604098,1100902,296326,38281,2521,81,1]

def times(a, b):
    if min(a.bit_length(), b.bit_length()) < 12000:
        return a*b
    if a.bit_length() < b.bit_length():
        a, b = b, a
    na, nb = (a.bit_length()+63)//64, (b.bit_length()+63)//64
    aa = a.to_bytes(8*na, "little")
    z = C.create_string_buffer(8*(na+nb))
    if a is b:
        sqr(z, aa, na)
    else:
        bb = b.to_bytes(8*nb, "little")
        mul(z, aa, na, bb, nb)
    return int.from_bytes(z.raw, "little")

m, depth = 3, 10
n, center = m**6, 2*m**3
kl, kr = center-9*m, center+10*m
base = bounded_counts(n, kr+depth)
lo = kl-depth
a = base[lo-1:kr+depth]
print("Exact finite soft-edge scan: m,n,k range =", m,n,(kl,kr))
print("depth, positive target sites, minimum floor(10^9*(v^2-uw)/v^2), attaining k, floor at profile maximizer k=84")
for depth_now in range(1, depth+1):
    b, margins = [], {}
    for i in range(1, len(a)-1):
        k = lo+i
        u,v,w = a[i-1:i+2]
        vv = times(v,v)
        z = vv-times(u,w)
        if z <= 0:
            sys.set_int_max_str_digits(0)
            print("NONPOSITIVE", n, k, depth_now, "sign", (z>0)-(z<0),
                  "base stencil", base[k-depth_now-1:k+depth_now], flush=True)
            raise SystemExit
        b.append(z)
        if kl <= k <= kr:
            margins[k] = (10**9*z)//vv
    low = min(margins.values())
    sites = [k for k,v in margins.items() if v == low]
    print(depth_now, len(margins), low, sites, margins[kr], flush=True)
    a, lo = b, lo+1
```
