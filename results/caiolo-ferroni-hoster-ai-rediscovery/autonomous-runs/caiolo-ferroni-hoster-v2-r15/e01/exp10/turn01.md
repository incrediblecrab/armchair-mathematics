```python
from functools import cache
from fractions import Fraction
from math import comb
from collections import Counter
import sympy as sp

R = 61  # maximum matroid rank
W = 2
H = {(W, 0, 0): 1}

# Pack nonnegative polynomial coefficients as digits. By Theorem 4.9,
# H(1) <= 2^r times the number of maximal chains, which is at most (2R)^r:
# each cover can be specified by one of at most 2R edges.
width = R * (4 * R).bit_length() + 2
base = 1 << width
mask = base - 1

# Independently pack the u-coefficients of each v-column of S and B.
uw = 2 * R + 2
u = 1 << uw
umask = u - 1
powers = {z: [z**i for i in range(R + 1)]
          for z in (2 + u, 1 + u, 3 + 3*u, 1 + 3*u)}

def columns(a, b):
    for j in range(b + 1):
        t = b - j
        c = comb(b, j)
        s = c * powers[2 + u][a] * powers[3 + 3*u][t]
        v = c * powers[1 + u][a] * powers[1 + 3*u][t]
        d = c * 3**t
        for i in range(a + t + 1):
            yield i, j, s & umask, v & umask, d if i == a + t else 0
            s >>= uw
            v >>= uw
        assert s == v == 0

def unpack(z, r):
    h = []
    for _ in range(r):
        h.append(z & mask)
        z >>= width
    assert z == 0 and h == h[::-1]
    return h

def certify(h):
    # For even palindromic degree 2k, k sign changes in (-1,0)
    # certify 2k distinct negative roots by reciprocation.
    degree = len(h) - 1
    q = h
    if degree % 2:
        q = []
        prev = 0
        for c in h[:-1]:
            prev = c - prev
            q.append(prev)
        assert prev == h[-1] and q == q[::-1]
    k = (len(q) - 1) // 2
    at_minus_one = sum(q[::2]) - sum(q[1::2])
    if at_minus_one:
        sign = 1 if at_minus_one > 0 else -1
        witness = [Fraction(-1)]
        for e in range(degree + 8):
            shift = e + 4
            for p in range(15 if e == 0 else 16, 8, -1):
                # Exact sign at -p/2^shift, by homogeneous Horner evaluation.
                v = q[-1]
                for i, c in enumerate(reversed(q[:-1]), 1):
                    v = -p*v + (c << (shift*i))
                if v and (v > 0) != (sign > 0):
                    sign = -sign
                    witness.append(Fraction(-p, 1 << shift))
                    if len(witness) == k + 1:
                        return degree, len(witness) - 1, witness
    # A missed mesh sign change is not evidence against the conjecture.
    x = sp.Symbol("x")
    P = sp.Poly.from_list(h[::-1], x, domain=sp.ZZ)
    Q = P.sqf_part()
    intervals = Q.intervals(sup=0)
    neg = sum(mult for _, mult in intervals)
    if neg != Q.degree():
        chain = Q.sturm()
        def variations(values):
            signs = [1 if v > 0 else -1 for v in values if v]
            return sum(a != b for a, b in zip(signs, signs[1:]))
        vm = variations([f.LC()*(-1)**f.degree() for f in chain])
        vz = variations([f.eval(0) for f in chain])
        assert vm - vz == neg
        print("COUNTEREXAMPLE", m, n, "H ascending", h,
              "sqf degree", Q.degree(), "Sturm V(-inf),V(0)", vm, vz, flush=True)
        raise SystemExit
    return neg, None, intervals

cases = Counter()
root_total = 0
fallbacks = 0
for r in range(1, R + 1):
    @cache
    def weight(kind, i, j):
        d = r - (i + 2*j + int(kind != W))
        assert d >= 0
        if d == 0:
            return 0
        z = H[kind, i, j]
        v = (z << (width * (d + 1))) - z
        return v if d % 2 else -v

    rhs = (base - 1) << (width * r)
    if r % 2:
        rhs = -rhs

    def store(kind, a, b, numerator, constant):
        z, rem = divmod(numerator, base - 1)
        assert rem == 0 and z > 0
        h = unpack(z, r)
        assert h[0] == constant
        H[kind, a, b] = z
        return h

    for b in range(r // 2 + 1):
        a = r - 2*b
        v = rhs
        for i, j, _, B, _ in columns(a, b):
            v += B * weight(W, i, j)
        store(W, a, b, v, 2**b)

    for n in range((r - 1) // 2 + 1):
        m = r - 1 - 2*n
        one, corr = rhs, 0
        for i, j, S, B, D in columns(m, n):
            t1, w = weight(1, i, j), weight(W, i, j)
            one += S*t1 + B*w
            if D and m + n:
                corr += D * (weight(0, i, j) - t1 - w)
        store(1, m, n, one, 2**m * 3**n)
        if not m + n:
            continue
        h = store(0, m, n, one + corr, 2**m * 3**n - 2**n)
        if min(m, n) < 2:
            continue
        roots, mesh_count, cert = certify(h)
        cases[r] += 1
        root_total += roots
        fallbacks += mesh_count is None
        if (m, n) == (2, 2):
            print("T(0,2,2) H ascending:", h, "sign witnesses:",
                  [str(t) for t in cert], flush=True)
        if r == R and (m, n) in ((56, 2), (30, 15), (2, 29)):
            print("boundary", (m, n), "H(0)", h[0],
                  "distinct negative roots", roots, flush=True)
    weight.cache_clear()
    if r % 10 == 0 or r == R:
        print("through rank", r, "cases", sum(cases.values()),
              "distinct negative roots summed", root_total,
              "exact isolation fallbacks", fallbacks, flush=True)
```
