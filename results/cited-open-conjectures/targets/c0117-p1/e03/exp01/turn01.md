```python
from math import factorial, comb, gcd
from itertools import permutations
from bisect import bisect_left
from time import monotonic
import ctypes as ct
from ctypes.util import find_library
import sys

start = monotonic()
N = 257
fac = [factorial(n) for n in range(N + 1)]
choose2 = [[comb(n, i)**2 for i in range(n + 1)] for n in range(N + 1)]
P = [[0] * (n + 1) for n in range(N + 1)]
P[0][0] = 1
prev_u = [1] + [0] * N

# Bornemann (35): b[t] = (t!)^2 4^t a_t, u[t] = (t!)^2 [z^t] f_k(z).
for k in range(1, N + 1):
    b = [0] * (N + 1)
    u = fac.copy()
    if k < N:
        b[k + 1] = k + 1
    for t in range(k + 1, N + 1):
        C = choose2[t]
        if t > k + 1:
            n = t - 1
            v = 2 * sum(i * (3*(n-i) + 1) * C[i] * b[i] * b[t-i]
                        for i in range(k + 1, t - k))
            v -= (4*n - 2) * t*t * b[n]
            b[t], rem = divmod(v, t * (n*n - k*k))
            assert rem == 0
        v = t*t*u[t-1] - sum(C[i] * b[i] * u[t-i] for i in range(k+1, t+1))
        u[t], rem = divmod(v, t)
        assert rem == 0
    for n in range(k, N + 1):
        P[n][k] = u[n] - prev_u[n]
    prev_u = u

for n, row in enumerate(P[1:], 1):
    assert sum(row) == fac[n] and min(row[1:]) > 0 and row[1] == row[n] == 1
    if n >= 2:
        assert row[2] == comb(2*n, n)//(n+1) - 1 and row[n-1] == (n-1)**2
for n in range(1, 9):
    row = [0] * (n+1)
    for p in permutations(range(n)):
        tails = []
        for x in p:
            i = bisect_left(tails, x)
            if i == len(tails):
                tails.append(x)
            else:
                tails[i] = x
        row[len(tails)] += 1
    assert row == P[n]
print("Exact rows verified through", N, "seconds", round(monotonic()-start, 2), flush=True)

# For fixed S, use base 256^w > max_j j!(S-j)!: no product coefficient carries.
# Use native GMP multiplication when available; the Python fallback is also exact.
word = ct.sizeof(ct.c_ulong)
libname = find_library("gmp")
mul = None
if libname and sys.byteorder == "little":
    lib = ct.CDLL(libname)
    if ct.c_int.in_dll(lib, "__gmp_bits_per_limb").value == word*8:
        mul = lib.__gmpn_mul
        mul.argtypes = [ct.c_void_p, ct.c_char_p, ct.c_long, ct.c_char_p, ct.c_long]
        mul.restype = ct.c_ulong
print("Product backend:", "GMP" if mul else "Python integers", flush=True)

def direct(j, h, d):
    return sum(P[j][i] * P[h][d-i] for i in range(max(0, d-h), min(j, d)+1))

def sweep():
    counts = [[0, 0, 0], [0, 0, 0]]  # negative, zero, positive on 2 <= d <= S
    min_abs = [None, None]
    witnesses = [[], []]
    products = pairs = 0
    m, n, d = 254, 256, 509
    r = direct(m, n, d)
    l = direct(m-1, n+1, d)
    num, den = l-r, r
    best, ties = None, 0
    cache, last_w = {}, 0
    for S in range(6, 511):
        lo = max(1, S-N)
        bits = (fac[lo] * fac[S-lo]).bit_length()
        w = word * ((bits + 8*word-1)//(8*word))
        if w != last_w:
            cache.clear()
            last_w = w

        def packed(j):
            if j not in cache:
                data = b"".join(v.to_bytes(w, "little") for v in P[j][:-1])
                data += (1).to_bytes(word, "little")
                cache[j] = data if mul else int.from_bytes(data, "little")
            return cache[j]

        buf = ct.create_string_buffer(S*w + 2*word) if mul else None
        inner = mid = None
        for j in range(S//2, lo-1, -1):
            h = S-j
            a, b = packed(j), packed(h)
            if mul:
                mul(buf, b, len(b)//word, a, len(a)//word)
                data = buf.raw
            else:
                data = (b*a).to_bytes(S*w+1, "little")
            outer = [int.from_bytes(data[i*w:(i+1)*w], "little") for i in range(S+1)]
            products += 1
            m, n = j+1, h-1
            if inner is not None and 2 <= m <= n <= 256 and n-m >= 2:
                pairs += 1
                assert outer[2] == mid[2] == inner[2] == outer[S] == mid[S] == inner[S] == 1
                counts[0][1] += 2
                counts[1][1] += 2
                for d in range(3, S):
                    L, R, I = outer[d], mid[d], inner[d]
                    D = L-R
                    H = D-(R-I)
                    counts[0][1 + (D > 0) - (D < 0)] += 1
                    counts[1][1 + (H > 0) - (H < 0)] += 1
                    if min_abs[0] is None or D < min_abs[0][0]:
                        min_abs[0] = (D, m, n, d)
                    if min_abs[1] is None or H < min_abs[1][0]:
                        min_abs[1] = (H, m, n, d)
                    if D < 0 and len(witnesses[0]) < 3:
                        assert (L, R) == (direct(m-1, n+1, d), direct(m, n, d))
                        witnesses[0].append((m, n, d, L, R))
                        print("Verified first-difference counterexample:", witnesses[0][-1], flush=True)
                    if H < 0 and len(witnesses[1]) < 3:
                        assert (L, R, I) == tuple(direct(m+s, n-s, d) for s in (-1, 0, 1))
                        witnesses[1].append((m, n, d, L, R, I))
                        print("Verified negative curvature:", witnesses[1][-1], flush=True)
                    a1, a2 = D*den, R*num
                    if a1 <= a2:
                        if a1 < a2:
                            g = gcd(D, R)
                            num, den, ties = D//g, R//g, 0
                        ties += 1
                        best = (m, n, d, L, R)
            inner, mid = mid, outer
        if S % 100 == 0:
            print("through S =", S, "pairs", pairs, "sign counts", counts,
                  "seconds", round(monotonic()-start, 1), flush=True)

    expected = [(m, n) for n in range(4, 257) for m in range(2, n-1)]
    assert pairs == len(expected)
    assert sum(counts[0]) == sum(counts[1]) == sum(m+n-1 for m,n in expected)
    print("Products, eligible pairs:", products, pairs)
    print("First and second difference counts [negative,zero,positive] on 2..S:", counts)
    print("Interior minima (difference,m,n,d):", min_abs)
    g = gcd(num, den)
    print("Minimum interior (L-R)/R:", (num//g, den//g), "multiplicity:", ties,
          "witness (m,n,d,L,R):", best)
    print("Negative witnesses, first and second:", witnesses)

sweep()
```
