```python
from collections import Counter
from functools import cache
from itertools import product, zip_longest

def trim(a):
    a = list(a)
    while a and not a[-1]:
        a.pop()
    return tuple(a)

def dominates(a, b):
    d = 0
    for x, y in zip_longest(a, b, fillvalue=0):
        d += x - y
        if d < 0:
            return False
    return d == 0

def add(a, b, sign=1):
    return trim(x + sign*y for x, y in zip_longest(a, b, fillvalue=0))

def mul(a, b):
    if not a or not b:
        return ()
    out = [0]*(len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return trim(out)

def binmul(a, e):
    if not a:
        return ()
    out = list(a) + [0]*e
    for i, x in enumerate(a):
        out[i+e] -= x
    return tuple(out)

def bindiv(a, e):
    if not a:
        return ()
    assert len(a) > e, ("nonpolynomial", e, len(a))
    out = list(a)
    for i in range(len(a)-e):
        out[i+e] += out[i]
    assert not any(out[-e:]), ("nonzero exact-division remainder", e)
    return tuple(out[:-e])

@cache
def predecessors(a, w):
    if not dominates(a, w) or len(a) > len(w) or len(w) < 2:
        return ()
    p = a + (0,)*(len(w)-len(a))
    ranges = [range(y, x+1) for x, y in zip(p, p[1:])]
    return tuple(trim(b) for b in product(*ranges)
                 if sum(b) == sum(w[:-1]) and dominates(b, w[:-1]))

@cache
def changed_columns(a, b):
    return frozenset(j for x, y in zip_longest(a, b, fillvalue=0)
                     for j in range(y+1, x+1))

@cache
def hlmono(a, w):
    if a == w:
        return (1,)
    out = ()
    for b in predecessors(a, w):
        v = hlmono(b, w[:-1])
        cols = changed_columns(a, b)
        for j in cols:
            if j > 1 and j-1 not in cols:
                e = b.count(j-1)
                assert e > 0
                v = binmul(v, e)
        out = add(out, v)
    return out

def key(c):
    return tuple(sorted((e, s) for e, s in c.items() if s))

@cache
def macstrip(a, b, k):
    # psi_{a/b}: b_b(x)/b_a(x) on changed rows, unchanged columns.
    c = Counter()
    cols = changed_columns(a, b)
    for i, y in enumerate(b):
        if a[i] == y:
            continue
        for j in range(1, y+1):
            if j in cols:
                continue
            leg = sum(z >= j for z in b[i+1:])
            u, v = y-j, a[i]-j
            c[k*u+leg+1] += 1
            c[k*(u+1)+leg] -= 1
            c[k*v+leg+1] -= 1
            c[k*(v+1)+leg] += 1
    return key(c)

@cache
def macpaths(a, w, k):
    if a == w:
        return ((),)
    out = []
    for b in predecessors(a, w):
        edge = macstrip(a, b, k)
        for path in macpaths(b, w[:-1], k):
            c = Counter(dict(path))
            c.update(dict(edge))
            out.append(key(c))
    return tuple(out)

def interval(lam, mu):
    p = lam + (0,)*(5-len(lam))
    gaps = [sum(p[:i])-sum(mu[:i]) for i in range(1, 5)]
    out = []
    for ds in product(*(range(g+1) for g in gaps)):
        d = (0,) + ds + (0,)
        a = tuple(p[i]+d[i]-d[i+1] for i in range(5))
        if a[-1] >= 0 and all(x >= y for x, y in zip(a, a[1:])):
            out.append(trim(a))
    return sorted(out)

def inverse_column(I, mu):
    col = {}
    for a in I:
        v = (1,) if a == mu else ()
        for b, w in col.items():
            if w and dominates(a, b):
                v = add(v, mul(hlmono(a, b), w), -1)
        col[a] = v
    return col

def monic_fraction(lam, col, k):
    terms = {}
    for w, v in col.items():
        if v:
            for path, count in Counter(macpaths(lam, w, k)).items():
                terms[path] = add(terms.get(path, ()), tuple(count*x for x in v))
    terms = {p:v for p,v in terms.items() if v}
    den = Counter()
    for path in terms:
        for e, s in path:
            den[e] = max(den[e], -s)

    # Clear all denominators, then sum integer polynomials by lossless
    # Kronecker packing. The l1 bound ensures unambiguous signed digits.
    products = []
    bound = 0
    for path, v in terms.items():
        c = den.copy()
        c.update(dict(path))
        assert all(s >= 0 for s in c.values())
        bound += sum(map(abs, v)) << sum(c.values())
        products.append((key(c), v))
    width = max(1, (bound.bit_length()+8)//8)
    bits = 8*width
    packed = 0
    for factors, v in products:
        z = sum(x << (bits*i) for i, x in enumerate(v))
        for e, s in factors:
            for _ in range(s):
                z -= z << (bits*e)
        packed += z
    base = 1 << bits
    raw = packed.to_bytes(width*(2+packed.bit_length()//bits), 'little', signed=True)
    num, carry = [], 0
    for i in range(0, len(raw), width):
        x = int.from_bytes(raw[i:i+width], 'little') + carry
        carry = int(x >= base//2)
        num.append(x-carry*base)
    return trim(num), den

def normalized(a, k, num, den):
    c = Counter()
    for i, x in enumerate(a):
        for j in range(1, x+1):
            leg = sum(y >= j for y in a[i+1:])
            c[k*(x-j)+leg+1] += 1
    c[1] -= sum(a)
    c.subtract(den)
    v = num
    for e, s in c.items():
        for _ in range(s):
            v = binmul(v, e)
    for e, s in c.items():
        for _ in range(-s):
            v = bindiv(v, e)
    return v

def stats(v):
    if not v:
        return "zero polynomial"
    lo = next(i for i, x in enumerate(v) if x)
    neg = [(i, x) for i, x in enumerate(v) if x < 0]
    return (lo, len(v)-1, v[lo:lo+3], v[-3:], v[lo:].count(0), len(neg), neg[:1])

print("stats: (low, high, first3, last3, internal_zeros, negatives, first_negative)")
for m in range(6, 10):
    lam = (2*m, 2*m-1, m-2, 3)
    mu = (2*m-1, 2*m-2, m-2, 4, 1)
    def complement(a):
        return trim(2*m-x for x in reversed(a+(0,)*(5-len(a))))
    lc, mc = complement(lam), complement(mu)
    I = interval(lam, mu)
    assert I[0] == mu and I[-1] == lam
    col = inverse_column(I, mu)
    print("m", m, "interval", len(I), "complement", lc, mc, flush=True)
    for k in (4, 7, 11):
        num, den = monic_fraction(lam, col, k)
        a = normalized(lam, k, num, den)
        b = normalized(lc, k, num, den)
        split = next(((i,x,y) for i,(x,y) in enumerate(zip_longest(a,b,fillvalue=0))
                      if x != y), None)
        print("k", k, "original", stats(a), "complement", stats(b),
              "first difference (d,A,Ac)", split, flush=True)
```
