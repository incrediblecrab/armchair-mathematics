```python
from collections import Counter
from fractions import Fraction
from functools import cache
from math import comb, factorial, lcm, prod
from sympy import factorint

def partitions(w, lo=1):
    if w == 0:
        yield ()
    for x in range(lo, w + 1):
        for tail in partitions(w - x, x):
            yield (x,) + tail

def ordered(t):
    return tuple(sorted(t))

def removals(t):
    for x, m in Counter(t).items():
        i = t.index(x)
        yield x, m, t[:i] + t[i+1:]

def cuts(t):
    blocks = tuple(Counter(t).items())
    def visit(i, left, right, multiplicity):
        if i == len(blocks):
            yield left, right, multiplicity
            return
        x, m = blocks[i]
        for k in range(m + 1):
            yield from visit(i + 1, left + (x,)*k, right + (x,)*(m-k),
                             multiplicity * comb(m, k))
    yield from visit(0, (), (), 1)

@cache
def odd(d):
    return prod(range(1, 2*d + 2, 2))

# Integer-normalized DVV (1-22): N = 24^g g! prod_i (2d_i+1)!! <tau_d>.
@cache
def N(t):
    n = len(t)
    z = sum(t) - n + 3
    assert n and z >= 0 and z % 3 == 0
    g = z // 3
    if g == 0:
        return (factorial(n-3) // prod(map(factorial, t))) * prod(map(odd, t))
    if n == 1:
        return odd(t[0])

    d, rest = t[0], t[1:]
    if d == 1:
        return 3 * (2*g + n - 3) * N(rest)
    merged = sum(m * (2*j + 1) * N(ordered(r + (d+j-1,)))
                 for j, m, r in removals(rest) if d+j >= 1)
    if d == 0:
        return merged

    handle = sum(N(ordered(rest + (a, d-2-a))) for a in range(d-1))
    separating = 0
    for left, right, mult in cuts(rest):
        w = sum(left) - len(left) + 2
        for a in range((-w) % 3, d-1, 3):
            h = (w+a) // 3
            if 0 <= h <= g:
                separating += (mult * comb(g, h) * N(ordered(left + (a,)))
                               * N(ordered(right + (d-2-a,))))
    assert separating % 2 == 0
    return merged + 12*g*handle + separating//2

def integral(g, t):
    assert sum(t) - len(t) == 3*g - 3
    return Fraction(N(t), 24**g * factorial(g) * prod(map(odd, t)))

# Independent KdV n-point recursion. K(k,t) extracts [x^t] (sum x)^k F_{g,n}.
@cache
def K(k, t):
    n = len(t)
    z = sum(t) - k - n + 3
    if z < 0 or z % 3:
        return Fraction(0)
    g = z // 3
    if g == 0:
        return Fraction(factorial(sum(t)), prod(map(factorial, t)))
    if n == 1:
        return Fraction(1, 24**g * factorial(g))
    if k:
        return sum((m*K(k-1, ordered(r + (x-1,)))
                    for x, m, r in removals(t) if x), Fraction(0))
    if t[0] == 0:
        return sum((m*K(0, ordered(r + (x-1,)))
                    for x, m, r in removals(t[1:]) if x), Fraction(0))
    if t[0] == 1:
        return (2*g+n-3)*K(0, t[1:])

    # Extract the coefficient with the last degree raised by one, then
    # undo multiplication by sum(x), triangularly in the largest degree.
    u = t[:-1] + (t[-1]+1,)
    rhs = K(4, u)/12
    rhs += sum((m*K(2, a)*K(2, b) for a, b, m in cuts(u) if a and b),
               Fraction(0))/2
    return rhs/(2*g+n-1) - sum(
        m*K(0, ordered(r + (x-1, u[-1])))
        for x, m, r in removals(t[:-1]) if x
    )

assert K(0, (2, 3)) == integral(2, (2, 3)) == Fraction(29, 5760)
assert integral(10, (2,2,2,3,12,12)) == Fraction(10405977474607597, 108182018772172800000)

for g, expected in [(10, 3010), (11, 5604)]:
    hist, hits, witness = Counter(), [], {}
    D = 1
    for parts in partitions(3*g-3):
        t = tuple(x+1 for x in parts)
        v = integral(g, t)
        assert v > 0
        den = v.denominator
        D = lcm(D, den)
        e = 0
        while den % 5 == 0:
            den //= 5
            e += 1
        hist[e] += 1
        if t.count(12) < 2:
            if e not in witness or (len(t), t) < (len(witness[e][0]), witness[e][0]):
                witness[e] = t, v
        if e >= 6:
            hits.append((t, v))
    assert hist.total() == expected
    print("genus", g, "tuples", hist.total(), "5-exponent histogram", sorted(hist.items()))
    print("D =", D, "factors =", factorint(D), "hits =", len(hits), flush=True)
    for t, v in hits:
        other = K(0, t)
        assert other == v, (g, t, v, other)
        print("KdV-verified hit:", g, t, v, flush=True)
    if not hits:
        e = max(witness)
        t, v = witness[e]
        assert K(0, t) == v
        print("KdV-verified maximum outside the two-tau_12 family:", e, t, v, flush=True)
```
