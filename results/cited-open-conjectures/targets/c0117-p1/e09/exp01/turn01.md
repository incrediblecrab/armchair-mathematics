```python
from math import gcd
from fractions import Fraction
from time import monotonic
import sys

N, K = 1000, 128
L, C = N + K - 1, 420
start = monotonic()
fac = [1]
for s in range(1, L + 1):
    fac.append(fac[-1] * s)

# H makes every [x^s] H*D_k(C*x) integral, with D_k the
# bounded-LIS generating function in the variable x=z^2.
t = fac[L]
for p in (2, 3, 5, 7):
    while t % p == 0:
        t //= p
H = t*t
unit = []
v = H
for s in range(L + 1):
    a, rem = divmod(v, fac[s]**2)
    assert rem == 0
    unit.append(a)
    v *= C
U = max(a*b for a, b in zip(unit, fac))
width = ( (8*(L+1)*(2*L*L+C)*(U*U//H+1)).bit_length() + 7 ) // 8

def pack(seq):
    return b"".join(x.to_bytes(width, "big") for x in seq)

try:
    from gmpy2 import mpz
except ImportError:
    from ctypes import (CDLL, Structure, POINTER, byref, c_int, c_ulong,
                        c_size_t, c_void_p, c_char_p, create_string_buffer)
    from ctypes.util import find_library
    lib = CDLL(find_library("gmp") or "libgmp.so.10")

    class Z(Structure):
        _fields_ = [("alloc", c_int), ("size", c_int), ("limbs", c_void_p)]

    P = POINTER(Z)
    def bind(name, *args):
        f = getattr(lib, "__gmpz_" + name)
        f.argtypes, f.restype = list(args), None
        return f

    init, clear = bind("init", P), bind("clear", P)
    load = bind("import", P, c_size_t, c_int, c_size_t, c_int, c_size_t, c_char_p)
    store = bind("export", c_void_p, POINTER(c_size_t), c_int, c_size_t,
                 c_int, c_size_t, P)
    mul, sub, add, quo = (bind(n, P, P, P) for n in ("mul", "sub", "add", "tdiv_q"))
    half = bind("fdiv_q_2exp", P, P, c_ulong)

    def packed_step(f, a, p, den, length):
        zs = [Z() for _ in range(6)]
        for z in zs:
            init(z)
        F, A, B, V, X, Y = zs
        try:
            for z, data in zip(zs, (f, a, p, den)):
                load(z, len(data), 1, 1, 1, 0, data)
            mul(X, F, A)
            mul(Y, B, B)
            sub(X, X, Y)
            half(Y, V, 1)
            add(X, X, Y)
            quo(Y, X, V)
            assert Y.size > 0
            out = create_string_buffer(max(length, Y.size * 16))
            count = c_size_t()
            store(out, byref(count), 1, 1, 1, 0, Y)
            assert count.value <= length
            return out.raw[:count.value].rjust(length, b"\0")
        finally:
            for z in zs:
                clear(z)
else:
    def packed_step(f, a, p, den, length):
        f, a, p, den = (mpz(int.from_bytes(b, "big")) for b in (f, a, p, den))
        return int((f*a-p*p+den//2)//den).to_bytes(length, "big")

# Gessel's Toeplitz determinants satisfy the Toda (Jacobi minor) identity.
# For F=H*D_k(C*x), it is C*F_{k-1}*F_{k+1}=F*(F'+xF'')-x*(F')^2.
# Evaluate at x=1/q, q=256^width, truncating F at degree h. In the
# residual after substituting the true degree-(h-1) output, all terms
# below degree h cancel. Each residual coefficient has absolute value
# <= (h+1)*(2*h^2+C)*U^2. The denominator is >= C*H, so after scaling
# by q^(h-1) the residual is < 1/2. Rounding recovers ALL digits exactly.
rows = {s: [0, 1] for s in range(257, N + 1)}
prev, cur = [H] + [0]*L, unit[:]
for k in range(1, K):
    h = len(cur)-1
    raw = memoryview(packed_step(
        pack(cur),
        pack(i*i*cur[i] for i in range(1, h+1)),
        pack(i*cur[i] for i in range(1, h+1)),
        pack(C*prev[i] for i in range(h+1)),
        h*width))
    nxt = [int.from_bytes(raw[i:i+width], "big") for i in range(0, len(raw), width)]
    assert nxt[0] == H
    for s, row in rows.items():
        p, rem = divmod(nxt[s]-cur[s], unit[s])
        assert rem == 0 and p > 0
        row.append(p)
    if k == 1:
        from math import comb
        for s in (8, 257, 512, 1000):
            assert nxt[s] == unit[s]*(comb(2*s, s)//(s+1))
    if k+1 <= 8:
        assert nxt[8]-cur[8] == unit[8]*[0,1,1429,14337,17557,6105,841,49,1][k+1]
    prev, cur = cur, nxt
    if (k+1) % 16 == 0:
        print("exact column", k+1, "seconds", round(monotonic()-start, 1), flush=True)

mode = {}
for s, row in rows.items():
    peak = max(row)
    tail = fac[s]-sum(row)
    assert 0 <= tail < peak
    mode[s] = row.index(peak)

def coeff(u, v, d):
    lo, hi = max(1, d-v), min(u, d-1)
    assert hi <= K and d-lo <= K
    return sum(rows[u][i]*rows[v][d-i] for i in range(lo, hi+1))

changes, pairs, tests = [], 0, 0
signs = [0, 0, 0]  # D negative, zero, positive
local = {}
best = None
for n in range(261, 1000):
    if mode[n] == mode[n+1]:
        continue
    changes.append(n)
    radius = 2*next(j for j in range(1, 5) if j**6 >= n)
    for m in (n-1, n-3):
        if mode[m-1] != mode[m]:
            continue
        pairs += 1
        center = mode[m]+mode[n]
        for d in range(center-radius, center+radius+1):
            inner, outer = coeff(m,n,d), coeff(m-1,n+1,d)
            D = outer-inner
            score = Fraction((n-m+1)*inner-m*D, (n-m+1)*inner)
            key = (n-m, n > 729)
            if key not in local or score > local[key][0]:
                local[key] = (score, (m,n,d))
            if best is None or score > best[0]:
                best = (score, (m,n,d), center, radius, inner, outer)
            tests += 1
            signs[1+(D>0)-(D<0)] += 1

print("mode changes:", changes)
print("pairs, tests, D signs (-,0,+):", pairs, tests, signs)
for key, (score, where) in sorted(local.items()):
    print("(n-m,n>729), maximizer, score approx:", key, where, float(score))
score, where, center, radius, inner, outer = best
print("global maximizer, center, radius, four modes:",
      where, center, radius, [mode[s] for s in (where[0]-1,where[0],where[1],where[1]+1)])
sys.set_int_max_str_digits(0)
print("exact maximum numerator:", score.numerator)
print("exact maximum denominator:", score.denominator)
print("maximum approx:", float(score))
if outer < inner:
    print("counterexample inner, outer, D:", inner, outer, outer-inner)
```
