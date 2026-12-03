```python
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, product
from sympy import Symbol, cyclotomic_poly

z = Symbol("z")
ONE = ((1,), Counter())
ZERO = ((), Counter())

@cache
def phi(d):
    return tuple(map(int, reversed(cyclotomic_poly(d, z, polys=True).all_coeffs())))

@cache
def divisors(h):
    assert h >= 1
    return tuple(d for d in range(2, h + 1) if h % d == 0)

def add_qint(f, h, sign):
    for d in divisors(h):
        f[d] += sign

def trim(p):
    while p and not p[-1]:
        p.pop()
    return tuple(p)

def mul(p, q):
    if not p or not q:
        return ()
    if len(p) > len(q):
        p, q = q, p
    if p == (1,):
        return q
    a = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        if x:
            for j, y in enumerate(q):
                a[i + j] += x * y
    return tuple(a)

def inflate(p, f):
    for d, e in f.items():
        for _ in range(e):
            p = mul(phi(d), p)
    return p

def div_phi(p, d):
    f = phi(d)
    h = len(f) - 1
    if len(p) <= h:
        return None
    a = list(p)
    q = [0] * (len(p) - h)
    for j in reversed(range(len(q))):
        x = q[j] = a[j + h]
        if x:
            for i in range(h):
                a[j + i] -= x * f[i]
    return None if any(a[:h]) else tuple(q)

def sumfrac(terms):
    terms = [(p, f) for p, f in terms if p]
    if not terms:
        return ZERO
    den = Counter()
    for _, f in terms:
        den |= f
    a = []
    for p, f in terms:
        v = inflate(p, den - f)
        if len(a) < len(v):
            a.extend([0] * (len(v) - len(a)))
        for i, x in enumerate(v):
            a[i] += x
    p = trim(a)
    if not p:
        return ZERO
    for d, e in list(den.items()):
        for _ in range(e):
            q = div_phi(p, d)
            if q is None:
                break
            p = q
            den[d] -= 1
    return p, +den

def weighted(v, f):
    p, den = v
    if not p:
        return ZERO
    net = Counter(f)
    net.subtract(den)
    return inflate(p, +net), -net

def conj(a):
    return tuple(sum(h >= j for h in a) for j in range(1, max(a) + 1))

def dom(a, b):
    return all(sum(a[:i]) >= sum(b[:i]) for i in range(1, len(a) + 1))

@cache
def strips(a, size):
    return tuple(b for b in product(*(range(y, x + 1) for x, y in zip(a, a[1:])))
                 if sum(a) - sum(b) == size)

@cache
def strip_weight(a, b, k):
    f = Counter()
    if k == 0:  # W: product of Gaussian binomials
        for x, y, v in zip(a, a[1:], b):
            n, r = x - y, min(x - v, v - y)
            for h in range(1, r + 1):
                add_qint(f, n - r + h, 1)
                add_qint(f, h, -1)
        assert all(e >= 0 for e in f.values())
    else:  # P(t,t^k): b_b(s)/b_a(s) in changed rows but unchanged columns
        old = b + (0,)
        changed_cols = {j for x, y in zip(a, old) for j in range(y + 1, x + 1)}
        for i, (x, y) in enumerate(zip(a, old)):
            if x == y:
                continue
            for j in range(1, y + 1):
                if j in changed_cols:
                    continue
                leg = sum(v >= j for v in a[i+1:])
                assert leg == sum(v >= j for v in old[i+1:])
                add_qint(f, y - j + k * (leg + 1), 1)
                add_qint(f, y - j + 1 + k * leg, -1)
                add_qint(f, x - j + 1 + k * leg, 1)
                add_qint(f, x - j + k * (leg + 1), -1)
    return f

@cache
def mon(a, content, k):
    assert len(a) == len(content) and sum(a) == sum(content)
    if not dom(a, content):
        return ZERO
    if len(a) == 1:
        return ONE
    return sumfrac(weighted(mon(b, content[:-1], k), strip_weight(a, b, k))
                   for b in strips(a, content[-1]) if dom(b, content[:-1]))

def hooks(lam, k):
    heights = conj(lam)
    return [k * (x - j) + heights[j-1] - i
            for i, x in enumerate(lam) for j in range(1, x + 1)]

def nstat(a):
    return sum(i * x for i, x in enumerate(a))

def run(m, k):
    eta, rho = (m+2, m, m-2, 0), (m, m-1, m-3, 4)
    interval = sorted((a for v in combinations_with_replacement(range(m+3), 4)
                       if sum(v) == 3*m for a in [v[::-1]]
                       if dom(eta, a) and dom(a, rho)), reverse=True)
    assert interval[0] == eta and interval[-1] == rho
    coords = {}
    for b in interval:
        assert mon(b, b, k) == ONE
        terms = [mon(eta, b, 0)]
        for a, (p, f) in coords.items():
            if p and dom(a, b):
                q, g = mon(a, b, k)
                terms.append((tuple(-v for v in mul(p, q)), f + g))
        coords[b] = sumfrac(terms)
    r = coords[rho]
    H = hooks(conj(rho), k)
    f = Counter(d for h in H for d in divisors(h))
    p, den = sumfrac([weighted(r, f)])
    assert not den, ("uncancelled denominator", m, k, den)
    U = k * nstat(rho) + nstat(conj(eta))
    assert len(p) == U + 1 and p[-1] == 1
    nz = [i for i, x in enumerate(p) if x]
    neg = [(i, x) for i, x in enumerate(p) if x < 0]
    lo = nz[0]
    print("m,k", (m,k), "interval", len(interval), "support", (lo,U),
          "gaps", U-lo+1-len(nz), "negatives", len(neg),
          "low4", p[lo:lo+4], "high4", p[-4:], "C(1)", sum(p), flush=True)
    if neg:
        print("CERTIFICATE", "lambda", conj(rho), "mu", conj(eta), "k", k,
              "first negative", neg[0], "r numerator low-to-high", r[0],
              "r denominator cyclotomic exponents", dict(r[1]),
              "original hook q-integer indices", H, flush=True)

for m in (7, 8, 10):
    for k in (2, 5):
        run(m, k)
```
