```python
from functools import cache
from math import comb, factorial
from time import monotonic

# Independent control: enumerate connected vertex partitions and apply
# -bar((chi^rev)^sgn)^(-1) directly, without quotient multiplicities.
def direct(p, q):
    n = p+q
    left = (1 << p)-1
    right = ((1 << n)-1)^left
    flats = []
    def visit(v, blocks):
        if v < n:
            bit = 1 << v
            for j in range(len(blocks)):
                blocks[j] |= bit
                visit(v+1, blocks)
                blocks[j] ^= bit
            visit(v+1, blocks+[bit])
        elif all(b.bit_count() == 1 or (b & left and b & right) for b in blocks):
            edges = sum(1 << (i*q+j) for b in blocks for i in range(p)
                        for j in range(q) if b & (1 << i) and b & (1 << (p+j)))
            flats.append((n-len(blocks), edges))
    visit(0, [])
    flats.sort()
    rank, edges = zip(*flats)
    H = [None]*len(flats)
    H[-1] = (1,)
    for i in reversed(range(len(flats)-1)):
        h = [0]*(rank[-1]-rank[i])
        mu = {i: 1}
        for j in range(i+1, len(flats)):
            if edges[i] & edges[j] != edges[i]:
                continue
            d = rank[j]-rank[i]
            z = [0]*(d+1)
            for k, v in mu.items():
                if edges[k] & edges[j] == edges[k]:
                    z[rank[k]-rank[i]] += v
            mu[j] = z[d] = -sum(z)
            acc = 0
            for a in range(d):
                acc -= (-1)**d*z[a]
                for b, c in enumerate(H[j]):
                    h[a+b] += acc*c
        H[i] = tuple(h)
    return len(flats), H[0]

nmax = 104
C = [[comb(i, j) for j in range(i+1)] for i in range(nmax+1)]
fac = [factorial(i) for i in range(nmax+1)]
@cache
def S(n, k):
    if k < 0 or k > n:
        return 0
    return int(k == 0) if not n else k*S(n-1, k)+S(n-1, k-1)

@cache
def hit(n, l, u):
    return sum((-1)**j*C[u][j]*(l+u-j)**n for j in range(u+1))

@cache
def blocks(a, b, c):
    if a > b:
        return blocks(b, a, c)
    v = [0]*(c+a+1)
    for l in range(c+1):
        m = S(c, l)
        if m:
            for u in range(a+1):
                z, r = divmod(hit(a, l, u)*hit(b, l, u), fac[u])
                assert not r
                v[l+u] += m*z
    return tuple((k, w) for k, w in enumerate(v) if w)

@cache
def canon(a, b, c):
    if a == 1:
        a, c = 0, c+1
    if b == 1:
        b, c = 0, c+1
    return min(a, b), max(a, b), c

def solver(limit):
    size = (fac[limit]*fac[limit-1]).bit_length()//8+1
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
                m = ca*cb
                for k, v in blocks(a-i, b-j, c):
                    d = s-i-j-k
                    if d:
                        row[d] += m*v*H(*canon(i, j, k))
        num = ((B-1) if s%2 else (1-B)) << (w*(s-1))
        for d, z in enumerate(row):
            if z:
                t = (z << (w*(d+1)))-z
                num += t if d%2 else -t
        z, r = divmod(num, B-1)
        assert not r
        return z

    def coeff(p, q):
        buf = H(p, q, 0).to_bytes((p+q-1)*size, 'little')
        h = tuple(int.from_bytes(buf[i:i+size], 'little') for i in range(0, len(buf), size))
        mu = sum((-1)**(p+k)*S(p, k)*fac[k-1]*k**q for k in range(1, p+1))
        assert h[0] == mu and h == h[::-1] and min(h) > 0
        return h
    return coeff, H.cache_clear

def gamma(h):
    d = len(h)-1
    g = []
    for k in range(d//2+1):
        g.append(h[k]-sum(z*C[d-2*j][k-j] for j, z in enumerate(g)))
    assert min(g) > 0
    return g

def val_sign(g, m, e):
    v = g[-1]
    shift = 0
    for z in reversed(g[:-1]):
        if e < 0:
            shift -= e
            v = (z << shift)-m*v
        else:
            v = z-((m*v) << e)
    return (v > 0)-(v < 0)

def grid(g):
    ratios = [a.bit_length()-b.bit_length() for a, b in zip(g, g[1:])]
    # Cache signs as the grid is refined; order from 0 towards -infinity.
    @cache
    def sign(m, e):
        j = (m & -m).bit_length()-1
        return val_sign(g, m >> j, e+j)
    for scale in (2, 4, 8, 16, 32, 64):
        old, changes = 1, 0
        for e in range(min(ratios)-2, max(ratios)+3):
            for m in range(scale, 2*scale):
                j = (m & -m).bit_length()-1
                v = sign(m >> j, e-scale.bit_length()+1+j)
                if v:
                    changes += v != old
                    old = v
        changes += old != (-1)**(len(g)-1)
        if changes == len(g)-1:
            return scale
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
    def var(seq):
        signs = [int(sp.sign(t)) for t in seq if t]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    return Q.degree(), var([f.LC()*(-1)**f.degree() for f in chain]), var([f.TC() for f in chain])

old = {(p, q) for p in range(2, 17)
       for q in range(p, (64 if p <= 4 else 40 if p <= 8 else 32-p)+1)}
assert len(old) == 388
new = set()
fallbacks = []
maxgrid = 0
def test(coeff, p, q):
    global maxgrid
    if (p, q) in old or (p, q) in new:
        return
    h = coeff(p, q)
    k = grid(gamma(h))
    if not k:
        cert = sturm(h)
        if cert[1]-cert[2] != cert[0]:
            print("COUNTEREXAMPLE", (p, q), "H ascending", h, "squarefree Sturm", cert, flush=True)
            raise SystemExit
        fallbacks.append(((p, q), cert))
    maxgrid = max(k, maxgrid)
    new.add((p, q))

coeff, clear = solver(52)
for p, q in [(3, 3), (3, 4)]:
    N, h = direct(p, q)
    assert h == coeff(p, q)
    g = gamma(h)
    print("direct definitions", (p, q), "flats", N, "H", h, "gamma", g,
          "squarefree Sturm", sturm(h), flush=True)
    if p == q:
        assert g == [31, 357, 175] and g[1]**2-4*g[0]*g[2] == 105749

g = gamma(coeff(4, 4))
print("K44 gamma", g, "signs at 0,-1/16,-1,-4:",
      [1, val_sign(g, 1, -4), val_sign(g, 1, 0), val_sign(g, 1, 2)], flush=True)

start = monotonic()
last_full = 32
for n in range(33, 53):
    for p in range(2, n//2+1):
        test(coeff, p, n-p)
    last_full = n
    if n%4 == 0:
        print("all p+q through", n, "union pairs", len(old|new),
              "elapsed", round(monotonic()-start, 1), flush=True)
    if monotonic()-start > 70:
        break
clear()

coeff, clear = solver(104)
qdone = 64
for q in range(65, 101):
    for p in range(2, 5):
        test(coeff, p, q)
    qdone = q
    if q%8 == 0:
        print("p=2,3,4 certified through q", q, "union pairs", len(old|new),
              "elapsed", round(monotonic()-start, 1), flush=True)
    if monotonic()-start > 140:
        break

allpairs = old|new
print("COMPLETE: original", len(old), "new", len(new), "union", len(allpairs),
      "sum of H degrees", sum(p+q-2 for p, q in allpairs),
      "exhaustive p+q <=", last_full, "thin max q", qdone,
      "largest new grid subdivisions/octave", maxgrid, "Sturm fallbacks", fallbacks, flush=True)
```
