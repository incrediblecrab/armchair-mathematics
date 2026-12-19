```python
import ctypes as ct
import ctypes.util
import math
import sys
import time
from array import array

import numpy as np

FIRST, LAST = 61, 80
started = time.monotonic()

def midpoint(m):
    return (5*m*(m-1) + 4) // 2

def divide_prefix(x, d):
    """In-place exact division by 1-q^d, truncated to len(x)."""
    rows, tail = divmod(len(x), d)
    if rows:
        z = x[:rows*d].reshape(rows, d)
        np.add.accumulate(z, axis=0, out=z)
        if tail:
            x[rows*d:] += z[-1, :tail]

def rectangle_buffer(w, h, length):
    lib = ctypes.util.find_library("gmp")
    gmp = ct.CDLL(lib) if lib and sys.byteorder == "little" else None
    bits = 8 * ct.sizeof(ct.c_ulong)
    if gmp is not None and ct.c_int.in_dll(gmp, "__gmp_bits_per_limb").value == bits:
        limbs = (math.comb(w+h, h).bit_length() + bits-1) // bits
        data = array("L", [0]) * (length*limbs)
        data[0] = 1
        raw = memoryview(data).cast("B")
        base = data.buffer_info()[0]
        stride = limbs * data.itemsize
        add, sub = gmp.__gmpn_add_n, gmp.__gmpn_sub_n
        for op in (add, sub):
            op.argtypes = [ct.c_void_p, ct.c_void_p, ct.c_void_p, ct.c_long]
            op.restype = ct.c_ulong

        # Each geometric-prefix coefficient is at most the sum of the
        # input Gaussian's coefficients, hence fits in its own limb slot.
        # After subtraction the output is another nonnegative Gaussian.
        def ratio(r, s, L):
            for lo in range(s, L, s):
                dst = base + lo*stride
                if add(dst, dst, dst-s*stride, min(s, L-lo)*limbs):
                    raise ArithmeticError("packed addition overflow")
            for hi in range(L, r, -r):
                lo = max(r, hi-r)
                dst = base + lo*stride
                if sub(dst, dst, dst-r*stride, (hi-lo)*limbs):
                    raise ArithmeticError("packed subtraction underflow")

        def coeff(k):
            return int.from_bytes(raw[k*stride:(k+1)*stride], "little")
        return ratio, coeff

    data = np.zeros(length, dtype=object)
    data[0] = 1
    def ratio(r, s, L):
        x = data[:L]
        divide_prefix(x, s)
        if r < L:
            x[r:] -= x[:-r]
    return ratio, data.__getitem__

def independent_certificate(m, candidates):
    K = candidates[-1][0]
    f = np.zeros(K+1, dtype=object)
    f[:min(K+1, 3)] = [1, -2, 1][:min(K+1, 3)]
    for j in range(1, m+1):
        r = 5*m+j
        if r <= K:
            f[r:] -= f[:-r]
        divide_prefix(f, j)
    for d in (2*m-1, 3*m-1):
        divide_prefix(f, d)
    for k, expected in candidates:
        if f[k] != expected:
            raise ArithmeticError((m, k, expected, f[k]))
    print("INDEPENDENT DEFINING-PRODUCT CERTIFICATE:",
          "n =", m//5, "k =", K, "[q^k]P_n =", f[K], flush=True)

m = 5*LAST
w, h = 5*m, m
ratio, coeff = rectangle_buffer(w, h, midpoint(m)+1)
for j in range(1, h+1):
    # Grow a w-by-(j-1) rectangle to w-by-j.
    ratio(w+j, j, min(w*j, midpoint(m))+1)

total = 0
for n in range(LAST, FIRST-1, -1):
    m = 5*n
    assert (w, h) == (5*m, m)
    T = midpoint(m)
    a, b = 2*m-1, 3*m-1
    ua_ring, ub_ring = [0]*a, [0]*b
    pa_ring, pb_ring = [0]*b, [0]*a
    guards = [None, None]
    extra_neg = [0, 0, 0]
    first_extra = [None, None, None]
    zero_count = [0, 0, 0]
    first_zeros = [[], [], []]
    candidates = []
    gm1 = gm2 = 0

    for k in range(T+1):
        g = coeff(k)
        C = g - 2*gm1 + gm2
        gm2, gm1 = gm1, g
        i, j = k % a, k % b
        ua = C + ua_ring[i]
        ub = C + ub_ring[j]
        pa = ua + pa_ring[j]
        pb = ub + pb_ring[i]
        if pa != pb:
            raise ArithmeticError(("ordering disagreement", n, k, pa, pb))
        ua_ring[i], ub_ring[j] = ua, ub
        pa_ring[j], pb_ring[i] = pa, pb
        if k == b+1:
            guards[0] = ua
        if k == a+1:
            guards[1] = ub
        if k == 1:
            assert (ua, ub, pa) == (-1, -1, -1)
        elif min(ua, ub, pa) <= 0:
            for t, value in enumerate((ua, ub, pa)):
                if value < 0:
                    extra_neg[t] += 1
                    if first_extra[t] is None:
                        first_extra[t] = (k, value)
                    if t == 2:
                        candidates.append((k, value))
                elif value == 0:
                    zero_count[t] += 1
                    if len(first_zeros[t]) < 8:
                        first_zeros[t].append(k)

    total += T+1
    if candidates:
        independent_certificate(m, candidates)
    print("n", n, "T", T, "guards(a,b)", guards,
          "extra-neg(a,b,p)", extra_neg, "first-extra", first_extra,
          "zeros(a,b,p)", list(zip(zero_count, first_zeros)),
          "pass(a,b)", [extra_neg[i] == 0 and guards[i] >= 1 for i in (0, 1)],
          flush=True)
    if n == FIRST:
        break
    if time.monotonic()-started > 235:
        print("Time checkpoint: next unscanned n =", n-1, flush=True)
        break

    # Shrink one side at a time. Every intermediate series is itself a
    # Gaussian polynomial, and the next n needs only this shorter prefix.
    L = midpoint(m-5)+1
    for _ in range(5):
        ratio(h, w+h, L)
        h -= 1
    for _ in range(25):
        ratio(w, w+h, L)
        w -= 1

print("Distinct (n,k) scanned:", total, flush=True)
```
