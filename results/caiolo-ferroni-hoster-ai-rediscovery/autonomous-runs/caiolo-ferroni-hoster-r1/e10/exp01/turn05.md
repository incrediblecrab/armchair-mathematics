```python
from fractions import Fraction
from math import comb, factorial
from operator import mul
from time import monotonic

# Isolate every zero of the Boolean gamma polynomial. Test whether these
# zeros themselves strictly alternate with those of every non-Boolean C.
def boolean(n):
    g = [1]
    for r in range(1, n):
        h = [0] * (1 + r//2)
        for i, c in enumerate(g):
            h[i] += (i+1)*c
            if i+1 < len(h):
                h[i+1] += 2*(r-1-2*i)*c
        g = h
    return tuple(g)

def sign(g, z):
    a, shift = -z.numerator, z.denominator.bit_length()-1
    assert z.denominator == 1 << shift
    v = g[-1]
    for k, c in enumerate(reversed(g[:-1]), 1):
        v = a*v + (c << (k*shift))
    return (v > 0) - (v < 0)

def boxes(g, n):
    for res in (16, 64, 256):
        out = []
        prev, s = Fraction(0), 1
        for e in range(-n-2, 2*n.bit_length()+4):
            step = Fraction(2)**e / res
            for i in range(res, 2*res):
                z = i*step
                w = sign(g, z)
                if not w:
                    continue
                if s != w:
                    a, b = prev, z
                    for _ in range(n+20):
                        mid = (a+b)/2
                        v = sign(g, mid)
                        if not v:
                            a = b = mid
                            break
                        if v == s:
                            a = mid
                        else:
                            b = mid
                    out.append((a, b))
                prev, s = z, w
        if len(out) == len(g)-1:
            return out
    raise ArithmeticError(("Boolean isolation", n))

def coefficients(n):
    d = (n-1)//2
    bits = (factorial(n) << n).bit_length()+2
    B = 1 << bits
    masks = [(1 << (bits*(d+1-j)))-1 for j in range(d+1)]
    f = [[]]
    for a in range(1, n+1):
        v, row = 0, []
        for j, m in enumerate(masks):
            v = (v + (1-B)*pow(1+j*(1-B), a-1, m+1)) & m
            row.append(v)
        f.append(row)
    tri = [[comb(n-1-2*i, j-i) for i in range(j)] for j in range(d+1)]
    def extend(row, a):
        return [(u*v)&m for u, v, m in zip(row, f[a], masks)]
    def walk(left, low, p, row):
        vals = extend(row, left)
        v = ((1-B)*sum(c << (bits*j) for j,c in enumerate(vals))) & masks[0]
        g = []
        for t in tri:
            g.append((v & (B-1)) - sum(map(mul, t, g)))
            v >>= bits
        assert min(g) > 0 and g[0] == 1
        yield p+(left,), tuple(g)
        for a in range(low, left//2+1):
            yield from walk(left-a, a, p+(a,), extend(row, a))
    yield from walk(n, 1, (), [1]*(d+1))

start = monotonic()
total = 0
for n in range(9, 51):
    tick = monotonic()
    bg = boolean(n)
    intervals = boxes(bg, n)
    scale = 1 << (factorial(n).bit_length()+64)
    rows = []
    for j, (a, b) in enumerate(intervals):
        # For z in [a,b], this dot product is <= scale*(-1)^j C(-z).
        row = []
        for k in range(len(bg)):
            bound = scale*(a**k if (j+k)%2 == 0 else -b**k)
            row.append(bound.numerator//bound.denominator)
        rows.append(row)
    count, issue = 0, None
    for p, g in coefficients(n):
        count += 1
        if p[-1] == 1:
            assert g == bg
            continue
        if n == 9 and p == (2,3,4):
            assert g == (1,123,1391,2422,366)
        for j, row in enumerate(rows):
            if sum(map(mul, row, g)) <= 0:
                a, b = intervals[j]
                issue = (p, g, j+1, str(a), str(b), sign(g,a), sign(g,b))
                break
        if issue:
            break
    if issue:
        print("bound inconclusive:", n, issue, flush=True)
        break
    total += count
    print(n, count, "all non-Boolean profiles strictly alternate with Boolean;",
          "cumulative", total, "seconds", round(monotonic()-start,1), flush=True)
    if monotonic()-start + 1.5*(monotonic()-tick) > 230:
        break
```
