```python
from math import comb, gcd
from functools import lru_cache
from collections import Counter
from fractions import Fraction

@lru_cache(maxsize=32768)
def column(d, h):
    return comb(d+h, h), (comb(d+h-1, h-1) if h else 0)

def transition(a, d, r):
    k = tuple(u+r-v for u, v in zip(a, d))
    if min(k) < 0 or any(s % 2 for s in k):
        return 0
    (A, X), (B, Y), (C, Z) = (column(v, s//2) for v, s in zip(d, k))
    return A*B*C - A*Y*Z - B*X*Z - C*X*Y - 2*X*Y*Z

def states(n):
    # n includes the root. The y,z exponents both have parity n-1.
    p = (n-1) % 2
    return [(n-y-z, y, z) for y in range(p, min(n,16)+1, 2)
            for z in range(p, min(n,16)-y+1, 2)]

def insert(P, r, targets):
    out = {}
    for d in targets:
        c = sum(w*transition(a,d,r) for a,w in P.items())
        assert c >= 0
        if c:
            out[d] = c
    return out

first = insert({(1,0,0): 1}, 5, states(6))
assert sum(first.values()) == 42

def direct(L, b):
    P = insert(first, 2*b, states(6+2*b))
    P = insert(P, 2*(L-b), states(6+2*L))
    targets = [(2*L-7, 2*j, 16-2*j) for j in range(9)]
    P = insert(P, 3, targets)
    c = tuple(P.get(d,0) for d in targets)
    assert c == c[::-1]
    return c

def gamma(c):
    g = []
    for j in range(5):
        g.append(c[j]-sum(v*comb(8-2*k,j-k) for k,v in enumerate(g)))
    assert all(c[j] == sum(v*comb(8-2*k,j-k) for k,v in enumerate(g)
                           if 0 <= j-k <= 8-2*k) for j in range(9))
    return g

def primitive(f):
    while f and not f[-1]:
        f.pop()
    d = gcd(*f)
    return [v//d for v in f] if f else []

def negrem(f, h):
    # Positive scaling at every elimination preserves Sturm signs.
    r = list(f)
    while len(r) >= len(h):
        k, a, b = len(r)-len(h), r[-1], h[-1]
        r = [abs(b)*v for v in r]
        for j,w in enumerate(h):
            r[k+j] -= (a if b > 0 else -a)*w
        r = primitive(r)
    return [-v for v in r]

def variations(values):
    signs = [v > 0 for v in values if v]
    return sum(a != b for a,b in zip(signs, signs[1:]))

def sturm(g):
    f = primitive(g[:])
    seq = [f]
    h = primitive([j*f[j] for j in range(1,len(f))])
    while h:
        seq.append(h)
        f,h = h,negrem(f,h)
    return (len(seq[0])-1, len(seq[-1])-1,
            variations(p[-1]*(-1)**(len(p)-1) for p in seq),
            variations(p[0] for p in seq))

def forward_table(rows):
    table = []
    while rows:
        table.append(list(rows[0]))
        rows = [tuple(y-x for x,y in zip(a,b)) for a,b in zip(rows,rows[1:])]
    return table

def octic_certificate(c):
    import sympy as sp
    t = sp.Symbol("t")
    p = sp.Poly.from_list(list(reversed(c)), t, domain="ZZ").sqf_part()
    seq = p.sturm()
    left = variations(int(sp.sign(f.LC()))*(-1)**f.degree() for f in seq)
    right = variations(int(sp.sign(f.LC())) for f in seq)
    return p.degree(), left, right, p.degree()-(left-right)

# Look also for a short sign certificate shared by all cuts.
probes = sorted({-Fraction(m,4)*Fraction(2)**e for e in range(-48,25)
                 for m in (4,5,6,7)})
weights = [tuple(x.numerator**j*x.denominator**(4-j) for j in range(5))
           for x in probes]
global_masks = [0]*len(probes)

def separators(masks):
    chosen = []
    for x,m in zip(probes,masks):
        if m == (1,2,1)[len(chosen)]:
            chosen.append(str(x))
            if len(chosen) == 3:
                return chosen
    return None

for L in (128,512,2048):
    table = forward_table([direct(L,b) for b in range(9,50)])
    degrees = [max(j for j,row in enumerate(table) if row[k]) for k in range(9)]
    hist = Counter()
    masks = [0]*len(probes)
    for b in range(1,L):
        if 9 <= b <= L-9:
            c = tuple(table[0])
            if b in (50,L//2,L-9):
                assert c == direct(L,b), (L,b,"interpolation mismatch")
            for j in range(len(table)-1):
                table[j] = [x+y for x,y in zip(table[j],table[j+1])]
        else:
            c = direct(L,b)
        assert c[0] > 0 and c == c[::-1]
        g = gamma(c)
        key = sturm(g)
        hist[key] += 1
        if key != (4,0,4,0):
            assert c == direct(L,b)
            cert = octic_certificate(c)
            print("exception L,b,i:",L,b,L-4,"octic ascending:",c,
                  "square-free degree,V(-inf),V(+inf),deficit:",cert,flush=True)
            if cert[-1] > 0:
                raise SystemExit
        for k,w in enumerate(weights):
            if masks[k] not in (1,2,0):
                continue
            v = sum(a*z for a,z in zip(g,w))
            masks[k] |= 1 if v < 0 else 2 if v > 0 else 4
        if L == 128 and b == 1:
            print("sample L=128,b=1 gamma ascending:",g,flush=True)
    print("L,i,cuts:",L,L-4,L-1,"interior coefficient degrees:",degrees,
          "histogram (degree,gcd degree,V(-inf),V(0)):",dict(hist),
          "common negative/positive/negative probes:",separators(masks),flush=True)
    global_masks = [a|b for a,b in zip(global_masks,masks)]
print("all-grid negative/positive/negative probes:",separators(global_masks))
```
