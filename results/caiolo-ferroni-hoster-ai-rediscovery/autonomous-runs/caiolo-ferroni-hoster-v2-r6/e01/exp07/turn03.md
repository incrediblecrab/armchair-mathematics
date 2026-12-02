```python
from functools import cache
from math import comb, factorial
from time import monotonic

start = monotonic()
C = [[comb(n, j) for j in range(n + 1)] for n in range(151)]
fac = [factorial(n) for n in range(151)]

@cache
def S(n, k):
    if k < 0 or k > n:
        return 0
    return int(k == 0) if n == 0 else k*S(n-1, k) + S(n-1, k-1)

@cache
def assign(n, ell, u):
    return sum((-1)**j*C[u][j]*(ell+u-j)**n for j in range(u+1))

@cache
def blocks(a, b, c):
    if a > b:
        return blocks(b, a, c)
    out = [0]*(c+a+1)
    for ell in range(c+1):
        m = S(c, ell)
        if m:
            for u in range(a+1):
                z, rem = divmod(assign(a, ell, u)*assign(b, ell, u), fac[u])
                assert rem == 0
                out[ell+u] += m*z
    return tuple((k, v) for k, v in enumerate(out) if v)

@cache
def canon(a, b, c):
    if a == 1:
        a, c = 0, c+1
    if b == 1:
        b, c = 0, c+1
    return min(a, b), max(a, b), c

def polynomials(nmax):
    # Theorem 4.9 bounds H(1) by 2^(s-1) times the number of maximal
    # chains, at most 2^(s-1) * product_{t=2}^s binom(t,2) = s!(s-1)!.
    nbytes = (fac[nmax]*fac[nmax-1]).bit_length()//8+1
    width = 8*nbytes
    B = 1 << width
    @cache
    def H(a, b, c):
        s = a+b+c
        if s == 1:
            return 1
        row = [0]*s
        for i, ca in enumerate(C[a]):
            for j, cb in enumerate(C[b]):
                w = ca*cb
                for k, v in blocks(a-i, b-j, c):
                    d = s-i-j-k
                    if d:
                        row[d] += w*v*H(*canon(i, j, k))
        num = ((B-1) if s%2 else (1-B)) << (width*(s-1))
        for d, z in enumerate(row):
            if z:
                t = (z << (width*(d+1)))-z
                num += t if d%2 else -t
        z, rem = divmod(num, B-1)
        assert not rem and z > 0
        return z

    def coefficients(p, q):
        buf = H(p, q, 0).to_bytes((p+q-1)*nbytes, 'little')
        h = tuple(int.from_bytes(buf[i:i+nbytes], 'little')
                  for i in range(0, len(buf), nbytes))
        mu = sum((-1)**(p+k)*S(p, k)*fac[k-1]*k**q for k in range(1, p+1))
        assert h[0] == mu and h == h[::-1] and min(h) > 0
        return h
    return coefficients, H.cache_clear

def gamma(h):
    d = len(h)-1
    g = []
    for k in range(d//2+1):
        g.append(h[k]-sum(z*C[d-2*j][k-j] for j, z in enumerate(g)))
    assert min(g) > 0
    return tuple(g)

def sign_at(g, m, e):
    # Homogeneous integer evaluation at -m*2^e.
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

def grid(g):
    degree = len(g)-1
    ratios = [a.bit_length()-b.bit_length() for a, b in zip(g, g[1:])]
    lo, hi = min(ratios)-2, max(ratios)+3
    for bits in range(1, 8):
        old, changes = 1, 0
        for e in range(lo, hi):
            for m in range(1 << bits, 2 << bits):
                v = sign_at(g, m, e-bits)
                if v:
                    changes += v != old
                    old = v
        changes += old != (-1)**degree
        if changes == degree:
            return 1 << bits
    return 0

def sturm(h):
    import sympy as sp
    x = sp.Symbol('x')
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
    def var(L):
        v = [int(sp.sign(t)) for t in L if t]
        return sum(a != b for a, b in zip(v, v[1:]))
    return Q.degree(), var([f.LC()*(-1)**f.degree() for f in seq]), var([f.TC() for f in seq])

seen = set()
total_roots = 0
max_subdiv = 0
fallbacks = 0

def test(coefficients, p, q):
    global total_roots, max_subdiv, fallbacks
    if (p, q) in seen:
        return
    h = coefficients(p, q)
    g = gamma(h)
    sub = grid(g)
    if not sub:
        deg, left, right = sturm(h)
        if left-right < deg:
            print("COUNTEREXAMPLE", (p, q), "H ascending", h,
                  "squarefree degree, V(-inf), V(0)", (deg, left, right), flush=True)
            raise SystemExit
        fallbacks += 1
        print("Sturm fallback", (p, q), (deg, left, right), flush=True)
    max_subdiv = max(max_subdiv, sub)
    total_roots += len(h)-1
    seen.add((p, q))

coeffs, clear = polynomials(72)
h = coeffs(3, 3)
g = gamma(h)
assert g == (31, 357, 175) and g[1]**2-4*g[0]*g[2] == 105749
print("control", h, g, "squarefree Sturm", sturm(h), flush=True)
for n in range(4, 73):
    for p in range(2, n//2+1):
        test(coeffs, p, n-p)
    if n%8 == 0:
        print("exhaustive through p+q =", n, "pairs", len(seen), "H roots", total_roots,
              "max subdivisions/octave", max_subdiv, "elapsed", round(monotonic()-start, 1),
              flush=True)
clear()

coeffs, clear = polynomials(150)
for p in range(2, 7):
    for q in range(p, 145):
        test(coeffs, p, q)
    print("thin extension through p =", p, "q <= 144; union pairs", len(seen),
          "H roots", total_roots, "max subdivisions/octave", max_subdiv,
          "elapsed", round(monotonic()-start, 1), flush=True)
print("COMPLETE", len(seen), total_roots, "Sturm fallbacks", fallbacks, flush=True)
```
