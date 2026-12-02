```python
from math import comb, gcd
from sympy import ZZ, primerange
from sympy.polys.rings import ring

R, p, u = ring("p,u", ZZ)
zero, one = R.zero, R.one

G = {(0, 0): one}
def gb(n, j):
    return G.get((n, j), zero)

for n in range(1, 8):
    for j in range(n + 1):
        G[n, j] = gb(n - 1, j - 1) + p**j * gb(n - 1, j)

def interval(n, counts, upper):
    h = [zero] * n + [(-1)**n * one]
    for j in range(1, n + 1):
        w = (-1)**(j + 1) * counts[j]
        for k, c in enumerate(upper[n - j]):
            for i in range(j + 1):
                h[k + i] = h[k + i] + w*c
    assert h[n] == zero and h[:n] == h[:n][::-1]
    return h[:n]

pg = [[one]]
for n in range(1, 8):
    pg.append(interval(n, [gb(n, j) for j in range(n + 1)], pg))

def gamma(r, t):
    counts = [gb(r, j) - t*gb(r - 1, j) + (t - 1)*gb(r - 2, j)
              for j in range(r + 1)]
    h = interval(r, counts, pg)
    g = []
    for i in range((r - 1)//2 + 1):
        g.append(h[i] - sum(c*comb(r - 1 - 2*k, i - k) for k, c in enumerate(g)))
    for i in range(r):
        assert h[i] == sum(c*comb(r - 1 - 2*k, i - k) for k, c in enumerate(g)
                           if 0 <= i - k <= r - 1 - 2*k)
    return g

def disc(g):
    if len(g) == 3:
        c, b, a = g
        return b*b - 4*a*c
    d, c, b, a = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def at(f, q):
    assert all(j == 0 for i, j in f)
    return sum(int(c)*q**i for (i, j), c in f.items())

def shifted_coeffs(f, shift, strip=0):
    a = [0] * (1 + max(i for i, j in f) - strip)
    for (i, j), c in f.items():
        assert j == 0 and i >= strip
        for k in range(i - strip + 1):
            a[k] += int(c)*comb(i - strip, k)*shift**(i - strip - k)
    return a

for r in (7, 6):
    A, C = gamma(r, zero), gamma(r, p - 1)
    print("rank", r, "two-direction endpoint: (degree in p, leading coefficient) by gamma index",
          [(max(i for i, j in f), int(f.LC)) for f in C])
    print("all endpoint gamma coefficients strictly positive for p>=2:",
          all(min(shifted_coeffs(f, 2)) > 0 for f in A + C))

    # For 0 <= t < p-1 put u=t/(p-1-t). Then A+u*C=(1+u)*Gamma.
    # A coefficientwise certificate in p-2,u covers all critical points at once.
    D = disc([a + u*c for a, c in zip(A, C)])
    v = min(i for i, j in D)
    content = gcd(*(int(c) for c in D.values()))
    print("discriminant common factor:", content, "* p^", v)
    for j in range(max(j for i, j in D) + 1):
        f = R.from_dict({(i, 0): c//content for (i, k), c in D.items() if k == j})
        if not f:
            print("u power", j, "identically zero")
            continue
        b = shifted_coeffs(f, 2, v)
        print("u power", j, "degree in p-2", len(b)-1, "min coefficient", min(b),
              "constant", b[0], "negative coefficient count", sum(x < 0 for x in b))

    tested = minima_at_two = 0
    first_bad = None
    for q in map(int, primerange(2, 252)):
        a, c = [at(f, q) for f in A], [at(f, q) for f in C]
        assert all((y-x) % (q-1) == 0 for x, y in zip(a, c))
        slope = [(y-x)//(q-1) for x, y in zip(a, c)]
        ds = []
        for t in range(q):
            g = [x+t*s for x, s in zip(a, slope)]
            d = disc(g)
            ds.append(d)
            tested += 1
            if (d <= 0 or min(g) <= 0) and first_bad is None:
                first_bad = (r, q, t, g, d)
        minima_at_two += ds[-1] == min(ds)
        if q == 2:
            print("p=2,t=1 exact gamma and discriminant:", c, ds[-1])
    print("integer cases:", tested, "first nonpositive:", first_bad,
          "primes with minimum discriminant at two directions:", minima_at_two)
```
