```python
from collections import Counter
from functools import cache
from math import factorial
import sympy as sp

x = sp.Symbol("x")
def poly(v):
    return sp.Poly.from_list(list(reversed(v)), x, domain=sp.QQ)

one, zero = poly([1]), poly([0])

def gcd0(a, b):
    g = a.gcd(b)
    return g.mul_ground(1 / g.eval(0))  # Normalize to constant term 1.

def coeffs(f):
    return list(reversed(f.all_coeffs()))  # Ascending powers of x.

def block(offsets, first):
    """Return enumerators of nonempty legal words, and of those using the exit."""
    counts = Counter(offsets)
    vals = sorted(counts)
    n = len(offsets)
    assert counts[vals[-1]] == 1
    # Pack the polynomial into an integer. Each length-r coefficient is at
    # most n!/(n-r)!, so multiplication by base is a carry-free shift.
    bits = factorial(n).bit_length() + 1
    base = 1 << bits
    units, full = [], 0
    stride = 1
    for v in vals:
        units.append(stride)
        full += counts[v] * stride
        stride *= counts[v] + 1
    rad = [counts[v] + 1 for v in vals]
    successors = [[j for j, w in enumerate(vals) if w <= v + 2] for v in vals]

    def available(state, j):
        return (state // units[j]) % rad[j] != 0

    @cache
    def tails(state, last):
        return 1 + base * sum(tails(state - units[j], j)
                              for j in successors[last] if available(state, j))

    def start(state):
        return base * sum(tails(state - units[j], j) for j, v in enumerate(vals)
                          if v in first and available(state, j))

    all_words = start(full)
    without_exit = start(full - units[-1])
    tails.cache_clear()

    def unpack(z):
        digits = []
        for _ in range(n + 1):
            z, d = divmod(z, base)
            digits.append(d)
        assert not z
        return poly(digits)

    # Inserting a fresh excursion immediately after the unique exit is
    # bijective: on return every unused old offset is legal, just as it
    # was directly after that exit. A second crossing is impossible.
    return unpack(all_words), unpack(all_words - without_exit)

def rotation(r):
    p = len(r)
    def bead(i):
        return r[(i - 1) % p]
    def d(i):
        return i - int(bead(i) == "B")
    limit = 2 - int(bead(0) == "B")
    first = {d(i) for i in (1, 2, 3) if d(i) <= limit} - {d(1)}
    if not first:
        return one, zero
    end = next(i for i in range(1, 2*p + 2)
               if bead(i-1) == bead(i) == "B" and bead(i+1) == "W"
               and d(i) >= max(first))
    assert d(end + 1) == d(end) + 2
    a, b = block([d(i) for i in range(1, end + 1)], first)
    return one + a, b

for m in (2, 3, 5, 6, 8):
    P = "BW" * m + "B"
    p = len(P)
    fresh = [i - int(P[(i-1) % p] == "B") for i in range(2, p+2)]
    a, y = block(fresh, {fresh[0]})
    raw = one - y
    g = gcd0(raw, a)
    X, D = a.exquo(g), raw.exquo(g)
    rotations = [rotation(P[s:] + P[:s]) for s in range(p)]
    A = sum((a for a, b in rotations), zero)
    B = sum((b for a, b in rotations), zero)
    common = D
    for _, b in rotations:
        common = gcd0(common, b)
    summed = gcd0(D, B)
    den = D.exquo(summed)
    num = (A*D + B*X).exquo(summed)
    assert gcd0(den, num) == one
    print(f"m={m}, p={p}; coefficient lists in ascending order")
    print(" fresh reduction =", coeffs(g), "D =", coeffs(D))
    print(" gcd individual =", coeffs(common), "gcd sum =", coeffs(summed))
    print(" H denominator =", coeffs(den), "degree =", den.degree())
    if den.degree() < p:
        print(" H numerator =", coeffs(num))
    if summed.degree() > common.degree():
        lost = summed.exquo(common)
        print(" factor lost only upon summation =", coeffs(lost))
        for s, (_, b) in enumerate(rotations):
            individual_den = D.exquo(gcd0(D, b))
            if not individual_den.rem(den).is_zero and not den.rem(individual_den).is_zero:
                pass  # The exact divisibility test below also covers this case.
            if not den.rem(individual_den).is_zero:
                print(" witness rotation =", P[s:]+P[:s], "B_s =", coeffs(b),
                      "individual denominator =", coeffs(individual_den))
                break
    print(flush=True)
```
