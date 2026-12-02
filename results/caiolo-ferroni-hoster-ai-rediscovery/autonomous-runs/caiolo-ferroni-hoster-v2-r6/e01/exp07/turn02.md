```python
from functools import cache
from math import comb, factorial
from time import monotonic

start = monotonic()
limits = {p: 64 if p <= 4 else 40 if p <= 8 else 32-p for p in range(2, 17)}
nmax = max(p+q for p, q in limits.items())
# H(1) <= 2^(s-1) times the number of maximal chains, by Theorem 4.9
# and the descent labeling. At t vertices there are at most binom(t,2) covers.
width = 8*((factorial(nmax)*factorial(nmax-1)).bit_length()//8+1)
B = 1 << width

@cache
def S(n, k):
    if k < 0 or k > n:
        return 0
    return int(k == 0) if n == 0 else k*S(n-1, k)+S(n-1, k-1)

@cache
def assign(n, ell, u):
    return sum((-1)**h*comb(u, h)*(ell+u-h)**n for h in range(u+1))

@cache
def blocks(a, b, c):
    counts = [0]*(c+min(a, b)+1)
    for ell in range(c+1):
        m = S(c, ell)
        if m:
            for u in range(min(a, b)+1):
                z, r = divmod(assign(a, ell, u)*assign(b, ell, u), factorial(u))
                assert r == 0
                counts[ell+u] += m*z
    return tuple((k, v) for k, v in enumerate(counts) if v)

@cache
def canon(a, b, c):
    if a == 1:
        a, c = 0, c+1
    if b == 1:
        b, c = 0, c+1
    return min(a, b), max(a, b), c

@cache
def H(a, b, c):
    s = a+b+c
    if s == 1:
        return 1
    row = [0]*s
    for i in range(a+1):
        for j in range(b+1):
            m = comb(a, i)*comb(b, j)
            for k, v in blocks(a-i, b-j, c):
                d = s-i-j-k
                if d:
                    row[d] += m*v*H(*canon(i, j, k))
    num = ((B-1) if s%2 else (1-B)) << (width*(s-1))
    for d, z in enumerate(row):
        if z:
            v = (z << (width*(d+1))) - z
            num += v if d%2 else -v
    value, rem = divmod(num, B-1)
    assert rem == 0 and value > 0
    return value

def coefficients(p, q):
    size = width//8
    raw = H(p, q, 0).to_bytes((p+q-1)*size, "little")
    h = tuple(int.from_bytes(raw[i:i+size], "little") for i in range(0, len(raw), size))
    mu = sum((-1)**(p+k)*S(p, k)*factorial(k-1)*k**q for k in range(1, p+1))
    assert h == h[::-1] and h[0] == mu and min(h) > 0
    return h

def gamma(h):
    d = len(h)-1
    g = []
    for k in range(d//2+1):
        g.append(h[k]-sum(z*comb(d-2*j, k-j) for j, z in enumerate(g)))
    assert min(g) > 0
    return g

def dyadic_sign(g, m, e):
    # Sign at y = -m * 2^e. Clear the denominator using shifts.
    v = g[-1]
    if e >= 0:
        t = -(m << e)
        for z in reversed(g[:-1]):
            v = v*t+z
    else:
        shift = -e
        for z in reversed(g[:-1]):
            v = (z << shift)-m*v
            shift -= e
    return (v > 0)-(v < 0)

def grid_certificate(g):
    degree = len(g)-1
    ratios = [a.bit_length()-b.bit_length() for a, b in zip(g, g[1:])]
    for bits in (1, 2, 3, 4, 5):
        old, changes = 1, 0
        for e in range(min(ratios)-2, max(ratios)+3):
            for m in range(1 << bits, 2 << bits):
                v = dyadic_sign(g, m, e-bits)
                if v:
                    changes += v != old
                    old = v
        changes += old != (-1)**degree
        if changes == degree:
            return bits
    return None

def sturm(h):
    import sympy as sp
    x = sp.Symbol("x")
    P = sp.Poly.from_list(h[::-1], x, domain=sp.ZZ)
    Q = P.exquo(P.gcd(P.diff())).primitive()[1]
    a, b = Q, Q.diff()
    seq = [a]
    while not b.is_zero:
        seq.append(b)
        r = -a.prem(b)
        if b.LC() < 0 and (a.degree()-b.degree()+1)%2:
            r = -r
        a, b = b, r.primitive()[1]
    def var(values):
        signs = [z > 0 for z in values if z]
        return sum(int(a != b) for a, b in zip(signs, signs[1:]))
    return Q.degree(), var([f.LC()*(-1)**f.degree() for f in seq]), var([f.TC() for f in seq])

h = coefficients(3, 3)
g = gamma(h)
D = g[1]**2-4*g[0]*g[2]
assert g == [31, 357, 175] and D == 105749
print("K33 control", h, g, D, "Sturm", sturm(h), flush=True)

total = roots = 0
for p, upper in limits.items():
    largest_grid = 0
    for q in range(p, upper+1):
        h = coefficients(p, q)
        g = gamma(h)
        bits = grid_certificate(g)
        if bits is None:
            cert = sturm(h)
            if cert[1]-cert[2] < cert[0]:
                print("COUNTEREXAMPLE", p, q, "H ascending", h, "squarefree Sturm", cert, flush=True)
                raise SystemExit
            print("Sturm fallback", (p, q), cert, flush=True)
        else:
            largest_grid = max(largest_grid, 1 << bits)
        total += 1
        roots += len(h)-1
        if (p, q) in {(2, 6), (4, 4), (6, 6)}:
            print("sample", (p, q), "gamma ascending", g, flush=True)
        if q%16 == 0 and upper-q >= 8:
            print("certified through", (p, q), "elapsed", round(monotonic()-start, 1), flush=True)
    print("ALL PASS p", p, "q", (p, upper), "max grid subdivisions/octave", largest_grid,
          "cumulative pairs", total, "elapsed", round(monotonic()-start, 1), flush=True)
print("TOTAL", total, "negative H roots with multiplicity", roots, "states", H.cache_info().currsize, flush=True)
```
