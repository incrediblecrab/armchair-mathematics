```python
from functools import cache
from math import comb, factorial
from time import monotonic

start = monotonic()
C = [[comb(n, j) for j in range(n+1)] for n in range(101)]

@cache
def S(n, k):
    if k < 0 or k > n:
        return 0
    return int(k == 0) if n == 0 else k*S(n-1, k) + S(n-1, k-1)

@cache
def blocks(a, b, c):
    # Independent multiplicity recurrence: remove one distinguished B vertex.
    if a > b:
        return blocks(b, a, c)
    if a == 0:
        return tuple(S(c, k)*k**b for k in range(c+1))
    row = [0]*(c+a+1)
    for k, v in enumerate(blocks(a, b-1, c)):
        row[k] += k*v  # Its old block remains valid.
    for t in range(1, a+1):
        for k, v in enumerate(blocks(a-t, b-1, c)):
            row[k+1] += C[a][t]*v  # Its old block now consists of t pure A vertices.
    return tuple(row)

@cache
def canon(a, b, c):
    if a == 1:
        a, c = 0, c+1
    if b == 1:
        b, c = 0, c+1
    return min(a, b), max(a, b), c

def solver(nmax):
    size = (factorial(nmax)*factorial(nmax-1)).bit_length()//8 + 1
    w = 8*size
    B = 1 << w
    @cache
    def H(a, b, c):
        s = a+b+c
        if s == 1:
            return 1
        row = [0]*s
        for i, ca in enumerate(C[a]):
            for j, cb in enumerate(C[b]):
                for k, v in enumerate(blocks(a-i, b-j, c)):
                    d = s-i-j-k
                    if v and d:
                        row[d] += ca*cb*v*H(*canon(i, j, k))
        num = (-1)**(s-1)*((B-1) << (w*(s-1)))
        for d, z in enumerate(row):
            if z:
                term = (z << (w*(d+1)))-z
                num += term if d%2 else -term
        val, rem = divmod(num, B-1)
        assert not rem
        return val
    def coeff(p, q):
        raw = H(p, q, 0).to_bytes((p+q-1)*size, 'little')
        h = tuple(int.from_bytes(raw[i:i+size], 'little') for i in range(0, len(raw), size))
        mu = sum((-1)**(p+k)*S(p, k)*factorial(k-1)*k**q for k in range(1, p+1))
        assert h[0] == mu and h == h[::-1] and min(h) > 0
        return h
    return coeff, H.cache_clear

def gamma(h):
    d = len(h)-1
    g = []
    for k in range(d//2+1):
        g.append(h[k]-sum(z*C[d-2*j][k-j] for j, z in enumerate(g)))
    assert min(g) > 0
    return tuple(g)

def sign(g, m, e):
    v = g[-1]
    if e >= 0:
        t = -(m << e)
        for z in reversed(g[:-1]):
            v = v*t+z
    else:
        for i, z in enumerate(reversed(g[:-1]), 1):
            v = (z << (-e*i))-m*v
    return (v > 0)-(v < 0)

def grid(g):
    ratios = [a.bit_length()-b.bit_length() for a, b in zip(g, g[1:])]
    for bits in range(1, 7):
        old, changes = 1, 0
        for e in range(min(ratios)-2, max(ratios)+3):
            for m in range(1 << bits, 2 << bits):
                v = sign(g, m, e-bits)
                if v:
                    changes += v != old
                    old = v
        changes += old != (-1)**(len(g)-1)
        if changes == len(g)-1:
            return 1 << bits
    return 0

def sturm(h):
    import sympy as sp
    x = sp.Symbol('x')
    P = sp.Poly.from_list(h[::-1], x, domain=sp.ZZ)
    Q = P.exquo(P.gcd(P.diff())).primitive()[1]
    a, b = Q, Q.diff()
    chain = [a]
    while not b.is_zero:
        chain.append(b)
        r = -a.prem(b)
        if b.LC() < 0 and (a.degree()-b.degree()+1)%2:
            r = -r
        a, b = b, r.primitive()[1]
    def var(L):
        v = [int(sp.sign(t)) for t in L if t]
        return sum(a != b for a, b in zip(v, v[1:]))
    return Q.degree(), var([f.LC()*(-1)**f.degree() for f in chain]), var([f.TC() for f in chain])

old = {(p, q) for p in range(2, 17)
       for q in range(p, (64 if p <= 4 else 40 if p <= 8 else 32-p)+1)}
new = set()
scales = set()
def test(coeff, p, q):
    if (p, q) in old or (p, q) in new:
        return
    h = coeff(p, q)
    k = grid(gamma(h))
    if not k:
        cert = sturm(h)
        print("squarefree Sturm", (p, q), cert, flush=True)
        if cert[1]-cert[2] < cert[0]:
            print("COUNTEREXAMPLE", (p, q), "H ascending", h, flush=True)
            raise SystemExit
    scales.add(k)
    new.add((p, q))

coeff, clear = solver(48)
h = coeff(3, 3)
g = gamma(h)
assert g == (31, 357, 175) and g[1]**2-4*g[0]*g[2] == 105749
print("independent block count K33:", h, g, sturm(h), flush=True)
g = gamma(coeff(4, 4))
print("K44:", g, "signs at 0,-1/16,-1,-4:",
      [1, sign(g, 1, -4), sign(g, 1, 0), sign(g, 1, 2)], flush=True)

for n in range(33, 49):
    for p in range(2, n//2+1):
        test(coeff, p, n-p)
    if n%4 == 0:
        print("all p+q <=", n, "certified; new pairs", len(new), flush=True)
    if monotonic()-start > 60:
        break
balanced_limit = n
clear()

coeff, clear = solver(100)
for q in range(65, 97):
    for p in (2, 3, 4):
        test(coeff, p, q)
    if q%8 == 0:
        print("thin extension through q =", q, "new pairs", len(new), flush=True)
    if monotonic()-start > 140:
        break
union = old | new
print("COMPLETE: p+q limit", balanced_limit, "thin q limit", q,
      "new", len(new), "union", len(union), "total H degree", sum(p+q-2 for p,q in union),
      "grid subdivisions/octave used in extension", sorted(scales), flush=True)
```
