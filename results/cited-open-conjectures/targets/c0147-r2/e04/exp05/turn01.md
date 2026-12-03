```python
from collections import Counter
from functools import cache
from itertools import permutations, product
from math import prod

# A factor vector represents a product of [d]_q to signed integer powers.
def pack(pairs):
    c = Counter()
    for d, e in pairs:
        assert d >= 1
        if d > 1:
            c[d] += e
    return tuple(sorted((d, e) for d, e in c.items() if e))

def mul(*fs):
    return pack(p for f in fs for p in f)

def cells(a):
    return ((i, j) for i, row in enumerate(a) for j in range(row))

def height(a, j):
    return sum(row > j for row in a)

def uv(a, i, j, k):
    arm, leg = a[i] - j - 1, height(a, j) - i - 1
    return arm + k*(leg+1), arm + 1 + k*leg

def b(a, i, j, k, sign):
    u, v = uv(a, i, j, k)
    return ((u, sign), (v, -sign))

@cache
def psi(a, z, k):
    # P_a[X+y]: product b_z/b_a in strip rows but not strip columns.
    pairs = []
    for i, j in cells(z):
        if a[i] > z[i] and height(a, j) == height(z, j):
            pairs.extend(b(z, i, j, k, 1))
            pairs.extend(b(a, i, j, k, -1))
    return pack(pairs)

@cache
def paths(a, w, k):
    # Coefficient of x^w in P_a, as an exact sum of factored rationals.
    if len(a) > len(w) or sum(a) != sum(w):
        return Counter()
    if not w:
        return Counter({(): 1})
    c = Counter()
    for zz in product(*(range(lo, hi+1) for hi, lo in zip(a, a[1:]+(0,)))):
        z = tuple(x for x in zz if x)
        if sum(z) != sum(a)-w[-1] or len(z) >= len(w):
            continue
        f = psi(a, z, k)
        for g, v in paths(z, w[:-1], k).items():
            c[mul(f, g)] += v
    return c

def schur_P(a, sigma, k):
    # Alternant extraction of [s_sigma] P_a in len(sigma) variables.
    delta = tuple(reversed(range(len(sigma))))
    c = Counter()
    for perm in permutations(range(len(sigma))):
        inv = sum(x > y for i, x in enumerate(perm) for y in perm[i+1:])
        w = tuple(sigma[i]+delta[i]-delta[p] for i, p in enumerate(perm))
        if min(w) >= 0:
            for g, v in paths(a, w, k).items():
                c[g] += (-1)**inv * v
    return {g: v for g, v in c.items() if v}

@cache
def corners(tau, sigma, k):
    # A_i = [k-1] E_tau * phi_{tau/xi} * (G_xi/E_xi) [s_sigma]P_xi.
    ans = []
    for i, row in enumerate(tau):
        if i+1 < len(tau) and tau[i+1] == row:
            continue
        j = row-1
        xi = tuple(x for x in (tau[:i]+(row-1,)+tau[i+1:]) if x)
        pairs = [(k-1, 1)]
        for r, s in cells(tau):
            pairs.append((uv(tau, r, s, k)[1], 1))
            if s == j:
                pairs.extend(b(tau, r, s, k, 1))
        for r, s in cells(xi):
            pairs.extend(b(xi, r, s, k, 1))
            if s == j:
                pairs.extend(b(xi, r, s, k, -1))
        f = pack(pairs)
        ans.append((j, {mul(f, g): v for g, v in schur_P(xi, sigma, k).items()}))
    return ans

def trim(a):
    while a and not a[-1]:
        a.pop()
    return a

def times_bracket(a, m):
    if not a:
        return []
    out, s, n = [], 0, len(a)
    for i in range(n+m-1):
        if i < n:
            s += a[i]
        if i >= m:
            s -= a[i-m]
        out.append(s)
    return out

def divide_bracket(a, m):
    if not a:
        return []
    out = []
    for i, x in enumerate(a):
        out.append(x - (a[i-1] if i else 0) + (out[i-m] if i >= m else 0))
    if len(a) < m or any(out[len(a)-m+1:]):
        return None
    return out[:len(a)-m+1]

def expand(terms):
    ds = [(dict(g), v) for g, v in terms.items() if v]
    if not ds:
        return []
    keys = sorted(set().union(*(g for g, _ in ds)))
    common = {d: min(g.get(d, 0) for g, _ in ds) for d in keys}
    p = []
    for g, v in ds:
        a = [v]
        for d in keys:
            for _ in range(g.get(d, 0)-common[d]):
                a = times_bracket(a, d)
        p.extend([0]*max(0, len(a)-len(p)))
        for i, x in enumerate(a):
            p[i] += x
    trim(p)
    for d, e in common.items():
        for _ in range(e):
            p = times_bracket(p, d)
    for d, e in common.items():
        for _ in range(-e):
            p = divide_bracket(p, d)
            if p is None:
                return None
    return p

def factorial(r):
    return tuple((d, 1) for d in range(2, r+1))

def stats(p):
    if not p:
        return "zero"
    lo = next(i for i, v in enumerate(p) if v)
    v = p[lo:]
    return (lo, len(p)-1, min(v), v.count(0), sum(x < 0 for x in v))

def test(tau, sigma, k, m, detail=False):
    R = k*m
    assert m > sigma[0] and R-1 >= tau[0]
    mu = (R-1,)+tau
    D = sum(uv(mu, i, j, k)[0]-1 for i, j in cells(mu))
    shift = m*k*(k-1)//2-k+1
    terms = Counter()
    for j, a in corners(tau, sigma, k):
        # The top row contributes [R-tau_1-1]! times tau_1 brackets;
        # the column of the removed corner gets its bracket increased by one.
        f = mul(factorial(R-tau[0]-1),
                pack((R-v-1+k*height(tau, v)+int(v == j), 1)
                     for v in range(tau[0])))
        for g, c in a.items():
            terms[mul(f, g)] += c
    p = expand(terms)
    assert p is not None, ("nonpolynomial", tau, k, m)
    p = trim([0]*shift+p)
    assert len(p) <= D+1
    padded = p+[0]*(D+1-len(p))
    assert padded == padded[::-1], ("reciprocity", tau, k, m)
    print("target", tau, "k,m", k, m, "D", D,
          "(first,last,min,holes,negatives)", stats(p),
          ("central", padded[D//2], "at_one", sum(p)) if detail else "", flush=True)
    if any(v < 0 for v in p):
        d = next(i for i, v in enumerate(p) if v < 0)
        print("NEGATIVE", mu, (m,)*k+sigma, k, d, p[d], flush=True)

def corner_certificate(tau, sigma, k, limit):
    # Once [r]! A_i has nonnegative coefficients for every i, all m with
    # km-tau_1-1 >= r and m>sigma_1 follow, not just the sampled targets.
    cert = []
    for j, a in corners(tau, sigma, k):
        for r in range(limit+1):
            f = factorial(r)
            p = expand({mul(g, f): c for g, c in a.items()})
            if p is not None and all(x >= 0 for x in p):
                cert.append((j+1, r, stats(p), sum(p)))
                break
        else:
            cert.append((j+1, "not certified through", limit))
    print("corner certificates (column,r,stats,value_at_one)", tau, "k", k, cert, flush=True)

small = (3, 2), (2, 1, 1)
lift = (4, 3, 2), (3, 3, 2)
for tau, sigma in (small, lift):
    for m in (4, 5, 6, 8, 12, 16):
        test(tau, sigma, 3, m, detail=(m == 4))
    corner_certificate(tau, sigma, 3, 16)
for k in (2, 4, 5, 6, 7, 8, 9, 10):
    test(*lift, k, 4, detail=(k == 4))
    corner_certificate(*lift, k, 4*k-5)
```
