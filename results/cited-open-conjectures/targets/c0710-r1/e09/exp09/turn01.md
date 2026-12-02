```python
from collections import Counter
from fractions import Fraction
from math import isqrt, lcm
from sympy import primerange

S = (7, 11, 13, 17, 19, 23, 29, 31, 37)
T = (0, 10)
anchors = (0, 1, 2, 5)
js = range(-51, 57)
window = (1 << 57) - 1
full = (1 << len(js)) - 1
anchor_mask = sum(1 << (j + 51) for j in anchors)

# y^2 = x^3 + 17*x^2 + 80*x + 100; None denotes infinity.
def add(P, Q, p=None):
    if P is None:
        return Q
    if Q is None:
        return P
    x, y = P
    u, v = Q
    red = (lambda z: z) if p is None else (lambda z: z % p)
    if x == u:
        if red(y + v) == 0:
            return None
        a, b = 3*x*x + 34*x + 80, 2*y
    else:
        a, b = v - y, u - x
    m = Fraction(a, b) if p is None else a * pow(b, -1, p) % p
    z = red(m*m - 17 - x - u)
    return z, red(m*(x-z) - y)

def mul(n, P, p=None):
    R = None
    while n:
        if n & 1:
            R = add(R, P, p)
        P = add(P, P, p)
        n //= 2
    return R

def order(p):
    P = (0, 10 % p)
    R = None
    for d in range(1, 2*p + 2):
        R = add(R, P, p)
        if R is None:
            return d
    raise AssertionError(("order not found", p))

P3 = mul(3, T)
assert P3[0] == 240
hits = [j for j in range(57) if isqrt(1 + 24*j)**2 == 1 + 24*j]
print("3T =", tuple(map(str, P3)), "slope =", P3[0]/10)
print("benchmark N=57:", len(hits), hits)
orders = {p: order(p) for p in S}
M = lcm(2, *orders.values())
print("orders:", orders, "M:", M)

def window_bounds(mask):
    return [((mask >> d) & window).bit_count() for d in range(52)]

ks = range(1, 33)
masks = {k: full for k in ks}
first_failure = {}
first_all_failed = None
used = []
for p in map(int, primerange(7, 3000)):
    if p in S:
        continue
    used.append(p)
    squares = {i*i % p for i in range((p+1)//2)}
    P = R = (0, 10 % p)
    H = mul(M, P, p)
    inv10 = pow(10, -1, p)
    for k in ks:
        R = add(R, H, p)  # R = (1+kM)T modulo p
        if R is None:     # pole: no restriction
            continue
        slope = R[0] * inv10 % p
        # If B is square and p does not divide B, a hit forces
        # (B+jA)/B = 1+j*slope to be a square modulo p, including zero.
        possible = sum(1 << (j+51) for j in js if (1+j*slope) % p in squares)
        assert possible & anchor_mask == anchor_mask, (p, k)
        masks[k] &= possible
    bounds = {k: max(window_bounds(masks[k])) for k in ks}
    for k in ks:
        if bounds[k] < 13:
            first_failure.setdefault(k, p)
    if len(first_failure) == 32 and first_all_failed is None:
        first_all_failed = p
        print("first all excluded at p =", p, "; primes used:", used)
        print("distribution of window maxima there:", sorted(Counter(bounds.values()).items()))
        print("first exclusion prime by k:", [first_failure[k] for k in ks])
    if all(masks[k] == anchor_mask for k in ks):
        break

print("last prime:", used[-1], "number used:", len(used))
print("final distribution of window maxima:", sorted(Counter(bounds.values()).items()))
print("candidates with exactly the four anchor indices left across the union:",
      sum(masks[k] == anchor_mask for k in ks), "of 32")
print("surviving k and starts:",
      {k: [d-51 for d, h in enumerate(window_bounds(masks[k])) if h >= 13]
       for k in ks if bounds[k] >= 13})
```
