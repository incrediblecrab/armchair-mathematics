```python
from functools import lru_cache
from fractions import Fraction
from math import comb, factorial, gcd
from collections import Counter
from time import monotonic

# C(g,A) = 24^g g! prod_{d in A} (2d+1)!! <A>_g.
# In this normalization DVV uses integer arithmetic throughout.
G = 21
w = [1]
for d in range(1, 62):
    w.append((2*d + 1) * w[-1])
scale = [24**g * factorial(g) for g in range(G + 1)]
choose = [[comb(g, h) for h in range(g + 1)] for g in range(G + 1)]

# Pack exponent multiplicities into disjoint bit fields.
shift, unit, mask, owner = [], [], [], []
for d in range(62):
    bits = max(3, (63 // max(1, d-1) + 1).bit_length())
    shift.append(len(owner))
    unit.append(1 << len(owner))
    mask.append(((1 << bits) - 1) << len(owner))
    owner.extend([d] * bits)

def first(k):
    return owner[(k & -k).bit_length() - 1]

@lru_cache(maxsize=512)
def subsets(k):
    # (submultiset, sum(d-1), number of marks, labeled multiplicity)
    if not k:
        return [(0, 0, 0, 1)]
    d = first(k)
    group = k & mask[d]
    c = group >> shift[d]
    tail = subsets(k - group)
    rows = tail.copy()
    for j in range(1, c + 1):
        u, t, b = j*unit[d], j*(d-1), comb(c, j)
        rows.extend((x+u, y+t, z+j, m*b) for x, y, z, m in tail)
    return rows

memo = [{} for _ in range(G + 1)]

def C(g, k, n):
    if n == 1:
        return w[3*g - 2]
    if g == 0 and n == 3:
        return 1
    val = memo[g].get(k)
    if val is not None:
        return val
    a = first(k)
    rest = k - unit[a]
    if a == 1:
        val = 3*(2*g + n - 3)*C(g, rest, n-1)
    else:
        val = 0
        scan = rest if a else rest & ~mask[0]
        while scan:
            b = first(scan)
            group = scan & mask[b]
            scan -= group
            val += ((group >> shift[b]) * (2*b+1)
                    * C(g, rest-unit[b]+unit[a+b-1], n-1))
        if a >= 2:
            t = a - 2
            for r in range(t//2 + 1):
                s = t-r
                val += (12 if r == s else 24)*g*C(
                    g-1, rest+unit[r]+unit[s], n+1)

            # Fix one labeled remaining mark on the left. Exchanging the
            # two components accounts exactly for DVV's factor of 1/2.
            b = first(rest)
            free = rest - unit[b]
            for x, excess, count, mult in subsets(free):
                offset = excess + b + 1
                for r in range((-offset) % 3, t+1, 3):
                    h = (offset+r)//3
                    val += (mult * choose[g][h]
                            * C(h, x+unit[b]+unit[r], count+2)
                            * C(g-h, free-x+unit[t-r], n-1-count))
    memo[g][k] = val
    return val

def integral(g, ds):
    den = scale[g]
    for d in ds:
        den *= w[d]
    return Fraction(C(g, sum(unit[d] for d in ds), len(ds)), den)

assert integral(2, (2, 3)) == Fraction(29, 5760)
assert integral(2, (2, 2, 2)) == Fraction(7, 240)

def v7(x):
    v = 0
    while x % 7 == 0:
        x //= 7
        v += 1
    return v

vw = list(map(v7, w))
vg = v7(scale[G])
powers = [7**j for j in range(100)]
power_index = {x: j for j, x in enumerate(powers)}

def profiles(total, lo, n, k, v):
    if n == 1:
        if total >= lo:
            d = total + 1
            yield k + unit[d], v + vw[d]
        return
    for part in range(lo, total//n + 1):
        d = part + 1
        yield from profiles(total-part, part, n-1, k+unit[d], v+vw[d])

def unpack(k):
    return tuple(d for d in range(62) for _ in range((k & mask[d]) >> shift[d]))

def certificate(k, e):
    ds = unpack(k)
    q = integral(G, ds)
    scaled = q * 7**e
    assert v7(q.denominator) == e
    residue = scaled.numerator * pow(scaled.denominator, -1, 7) % 7
    return ds, str(q), residue

def run():
    start = monotonic()
    hist = Counter()
    lower = None
    for n in range(1, 31):
        for k, vden in profiles(60, 2, n, 0, vg):
            numerator = C(G, k, n)
            canceled = gcd(numerator, powers[vden])
            e = vden - power_index[canceled]
            assert e <= 8
            hist[e] += 1
            if e == 8:
                print("NONZERO: profile, reduced integral, 7^8 I mod 7:",
                      certificate(k, e), flush=True)
                return
            if e == 7 and lower is None:
                lower = certificate(k, e)
                print("Lower witness: profile, reduced integral, 7^7 I mod 7:",
                      lower, flush=True)
        print("finished n =", n, "cumulative profiles =", sum(hist.values()),
              "seconds =", round(monotonic()-start, 1), flush=True)
    assert sum(hist.values()) == 134647
    print("Denominator-exponent histogram:", sorted(hist.items()))
    print("7^8 I mod 7: zero for", sum(hist.values()), "profiles")
    print("Lower witness:", lower)

run()
```
