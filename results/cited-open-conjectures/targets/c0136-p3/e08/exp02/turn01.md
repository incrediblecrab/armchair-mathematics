```python
from collections import defaultdict
from fractions import Fraction
from functools import cache
from math import factorial, prod

def df(k):
    return prod(range(1, k + 1, 2))

def splits(e, m):
    for a in range(e + 1):
        for b in range(m + 1):
            yield a, b, e - a, m - b

# Set dispersion to one: at x=0 the requested coefficient has unique genus.
# Write t_d = 4^d (2d-1)!! s_d for d=5,7. All polynomials below are integral.
# H_n = 4^n b_n for the scalar KdV resolvent b(lambda)=sum b_n lambda^-n.
# G_n = sum_{i+j=n} H_i H_j; P_n denotes the x-derivative of H_n.
# Each cached value is [s5^e s7^m], represented by a polynomial in x.
def add_product(out, factor, left, i, right, j, e, m):
    for a, b, c, d in splits(e, m):
        L = poly(left, i, a, b)
        if not L:
            continue
        R = poly(right, j, c, d)
        for k, v in L.items():
            f = factor * v
            for l, w in R.items():
                out[k + l] += f * w

@cache
def poly(tag, n, e, m):
    out = defaultdict(int)
    if tag == "U":
        if e == m == 0:
            return {1: 1}
        # Differentiated string equation: u = x + s5 H_5 + s7 H_7.
        if e:
            out.update(poly("H", 5, e - 1, m))
        if m:
            for k, v in poly("H", 7, e, m - 1).items():
                out[k] += v
    elif tag == "P":
        return {k - 1: k * v for k, v in poly("H", n, e, m).items() if k}
    elif n == 0:
        return {0: 1} if e == m == 0 else {}
    elif tag == "G":
        # Resolvent identity:
        # G_n = 8u G_{n-1} + G_{n-1}'' - 3 sum_{i+j=n-1} H_i' H_j'.
        add_product(out, 8, "U", 1, "G", n - 1, e, m)
        for k, v in poly("G", n - 1, e, m).items():
            if k >= 2:
                out[k - 2] += k * (k - 1) * v
        for i in range(1, (n - 1) // 2 + 1):
            j = n - 1 - i
            add_product(out, -3 if i == j else -6, "P", i, "P", j, e, m)
    elif tag == "H":
        out.update(poly("G", n, e, m))
        for i in range(1, n // 2 + 1):
            j = n - i
            add_product(out, -1 if i == j else -2, "H", i, "H", j, e, m)
        assert all(v % 2 == 0 for v in out.values())
        return {k: v // 2 for k, v in out.items() if v}
    else:
        raise ValueError(tag)
    return {k: v for k, v in out.items() if v}

def jet(tag, n, e, m, r=0):
    return factorial(r) * poly(tag, n, e, m).get(r, 0)

@cache
def C(n, e, m):
    # Scaled lower-left entry of the traceless matrix resolvent, at x=0.
    if n == -1:
        return int(e == m == 0)
    uh = sum(jet("U", 1, a, b) * jet("H", n, c, d)
             for a, b, c, d in splits(e, m))
    return jet("H", n + 1, e, m) - 8 * uh - 2 * jet("H", n, e, m, 2)

def omega_raw(i, j, m):
    # Extract lambda^(-i-1) mu^(-j-1) from the two-point trace formula,
    # expanding (lambda-mu)^(-2) in mu/lambda.
    total = 0
    for s in range(i + 1):
        L, M = i - 1 - s, j + 1 + s
        for a, b, c, d in splits(1, m):
            term = C(L, a, b) * jet("H", M, c, d)
            if L >= 0:
                term += jet("H", L, a, b) * C(M, c, d)
                term += 2 * jet("H", L, a, b, 1) * jet("H", M, c, d, 1)
            total += (s + 1) * term
    return total

def integral(m):
    raw = omega_raw(3, 4, m)
    assert raw == omega_raw(4, 3, m) and raw > 0
    scale = 4**8 * df(7) * df(9) * (4**5 * df(9)) * (4**7 * df(13))**m
    return Fraction(factorial(m) * raw, scale), raw

# Independent labelled DVV check at the start of this same family.
@cache
def dvv(ds):
    n = len(ds)
    h = sum(ds) + 3 - n
    if not n or h < 0 or h % 3:
        return Fraction(0)
    g = h // 3
    if 2*g - 2 + n <= 0:
        return Fraction(0)
    if g == 0:
        return Fraction(factorial(n - 3), prod(factorial(d) for d in ds))
    if n == 1:
        return Fraction(1, 24**g * factorial(g))
    k, t = ds[0], ds[1:]
    def call(seq):
        return dvv(tuple(sorted(seq)))
    if k == 0:
        return sum(call(t[:i] + (v - 1,) + t[i+1:])
                   for i, v in enumerate(t) if v)
    if k == 1:
        return (2*g - 3 + n) * dvv(t)
    z = sum((df(2*k + 2*v - 1) // df(2*v - 1))
            * call(t[:i] + (k + v - 1,) + t[i+1:]) for i, v in enumerate(t))
    for a in range(k - 1):
        b = k - 2 - a
        w = call((a, b) + t)
        for mask in range(1 << len(t)):
            left = tuple(v for i, v in enumerate(t) if mask >> i & 1)
            right = tuple(v for i, v in enumerate(t) if not (mask >> i & 1))
            w += call((a,) + left) * call((b,) + right)
        z += Fraction(df(2*a + 1) * df(2*b + 1), 2) * w
    return Fraction(z, df(2*k + 1))

for m in (0, 1):
    assert integral(m)[0] == dvv((3, 4, 5) + (7,)*m)

def v5(n):
    assert n > 0
    v = 0
    while n % 5 == 0:
        n //= 5
        v += 1
    return v

for m in (23, 18, 13):
    value, raw = integral(m)
    a, b = value.as_integer_ratio()
    va, vb = v5(a), v5(b)
    unit = (a // 5**va) * pow(b // 5**vb, -1, 125) % 125
    print("m =", m, "g =", 2*m + 4, "v5(I) =", va - vb,
          "unit mod 125 =", unit, "v5(raw) =", v5(raw),
          "raw unit mod 125 =", (raw // 5**v5(raw)) % 125, flush=True)
    if va - vb < -(m + 2):
        print("COUNTEREXAMPLE:", value, flush=True)
```
