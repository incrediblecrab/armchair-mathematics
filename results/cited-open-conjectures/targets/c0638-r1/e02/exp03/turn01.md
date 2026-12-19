```python
import ctypes as ct
import ctypes.util
import hashlib
from math import comb, factorial, gcd
from sympy import nextprime

m = 3
n, k = m**6, 2*m**3
N = n + k
fac = factorial(n)

# Work modulo M > n!. Its smallest prime factor exceeds N:
# for p | M, the multiplicative order of 2 modulo p is the prime b.
b = int(nextprime(max(fac.bit_length(), N)))
M = (1 << b) - 1
assert M > fac and gcd(factorial(N), M) == 1
width = (2*b + (N+1).bit_length() + 7) // 8

try:
    from gmpy2 import mpz
    def packed_product(x, y):
        v = mpz.from_bytes(x, "little") * mpz.from_bytes(y, "little")
        return v.to_bytes(len(x) + len(y), "little")
except ImportError:
    lib = ct.CDLL(ctypes.util.find_library("gmp"))
    class Z(ct.Structure):
        _fields_ = [("alloc", ct.c_int), ("size", ct.c_int), ("limbs", ct.c_void_p)]
    ptr = ct.c_void_p
    def bind(name, args, result=None):
        fn = getattr(lib, "__gmpz_" + name)
        fn.argtypes, fn.restype = args, result
        return fn
    init = bind("init", [ptr])
    clear = bind("clear", [ptr])
    load = bind("import", [ptr, ct.c_size_t, ct.c_int, ct.c_size_t,
                           ct.c_int, ct.c_size_t, ptr])
    dump = bind("export", [ptr, ptr, ct.c_int, ct.c_size_t,
                           ct.c_int, ct.c_size_t, ptr], ptr)
    times = bind("mul", [ptr, ptr, ptr])
    regs = [Z(), Z(), Z()]
    u, v, w = map(ct.byref, regs)
    for reg in (u, v, w):
        init(reg)
    def packed_product(x, y):
        load(u, len(x), -1, 1, 0, 0, x)
        load(v, len(y), -1, 1, 0, 0, y)
        times(w, u, v)
        out = ct.create_string_buffer(len(x) + len(y))
        dump(out, None, -1, 1, 0, 0, w)
        return out.raw

def reduce(x):
    x = (x & M) + (x >> b)
    x = (x & M) + (x >> b)
    return x - M if x >= M else x

def mul(a, c, h):
    # Kronecker substitution: each unsigned convolution coefficient fits
    # in one width-byte digit, so there are no inter-coefficient carries.
    x = b"".join(t.to_bytes(width, "little") for t in a[:h])
    y = b"".join(t.to_bytes(width, "little") for t in c[:h])
    buf = memoryview(packed_product(x, y))
    return [reduce(int.from_bytes(buf[i:i+width], "little"))
            for i in range(0, h*width, width)]

def quotient(a, d):
    assert d[0] == 1
    if len(d) == 1:
        return a
    h = len(a)
    inv = [1]
    while len(inv) < h:
        s = len(inv)
        t = min(2*s, h)
        err = mul(d[:t], inv, t)[s:]
        inv.extend((-x) % M for x in mul(inv, err, t-s))
    return mul(a, inv, h)

# F_0=1, F_1=sum z^r/(r!)^2. Each radial Toda step loses one degree.
prev = [1]
cur = [0]*(N+1)
cur[N] = pow(factorial(N)**2, -1, M)
for r in range(N, 0, -1):
    cur[r-1] = r*r*cur[r] % M

A = []
for j in range(1, k+2):
    if j == 2 or k-2 <= j <= k+1:
        count = (fac**2 * cur[n]) % M
        if j == 2:
            assert count == comb(2*n, n)//(n+1)
        if j >= k-2:
            A.append(count)
    if j == k+1:
        break
    h = len(cur)-1
    deriv = [(r*cur[r]) % M for r in range(1, h+1)]
    radial = [((r+1)*x) % M for r, x in enumerate(deriv)]
    lhs = mul(cur, radial, h)
    rhs = [0] + mul(deriv, deriv, h-1)
    # F_{j+1} F_{j-1} = F_j (z F'_j)' - z (F'_j)^2.
    nxt = quotient([(x-y) % M for x, y in zip(lhs, rhs)], prev)
    assert nxt[0] == 1
    prev, cur = cur, nxt

assert 0 < A[0] < A[1] < A[2] < A[3] <= fac
P = [y-x for x, y in zip(A, A[1:])]
G = P[1]**2 - P[0]*P[2]
S = 10**15
print("m,n,k =", m, n, k, "; sign(G) =", (G > 0) - (G < 0))
print("floor(10^15 * m * P_i / n!) =", [S*m*x//fac for x in P])
print("floor(10^15 * G / P_center^2) =", S*G//P[1]**2)
print("floor(10^15 * m^4 * G / (n!)^2) =", S*m**4*G//fac**2)
print("SHA256 of each exact count in decimal, k-1 through k+1 =",
      [hashlib.sha256(str(x).encode("ascii")).hexdigest() for x in P])
if G < 0:
    print("counterexample counts =", P)
    print("exact negative gap =", G)
```
