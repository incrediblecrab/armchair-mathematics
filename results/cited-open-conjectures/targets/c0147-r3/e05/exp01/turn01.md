```python
from collections import Counter
from functools import cache
from itertools import groupby, product
from operator import add, sub

# A polynomial is its list of integer coefficients, constant term first.
def combine(a, b, sign=1):
    if not b:
        return a
    if not a:
        return b if sign == 1 else [-x for x in b]
    t = list(map(add if sign == 1 else sub, a, b))
    if len(a) > len(b):
        t.extend(a[len(b):])
    elif len(b) > len(a):
        t.extend(b[len(a):] if sign == 1 else (-x for x in b[len(a):]))
    while t and not t[-1]:
        t.pop()
    return t

def mulq(a, m):
    assert m >= 1
    if not a or m == 1:
        return a
    t = []
    v = 0
    for i in range(len(a) + m - 1):
        if i < len(a):
            v += a[i]
        if i >= m:
            v -= a[i-m]
        t.append(v)
    return t

def divq(a, m):
    assert m >= 1
    if not a or m == 1:
        return a
    assert len(a) >= m
    # (1-q^m) quotient = (1-q) dividend. Check the entire remainder.
    t = []
    last = 0
    for i, v in enumerate(a + [0]):
        t.append(v - last + (t[i-m] if i >= m else 0))
        last = v
    size = len(a) - m + 1
    assert not any(t[size:]), ("inexact division", m)
    return t[:size]

def scale(a, factors):
    if not a:
        return a
    for m, e in factors.items():
        for _ in range(max(0, e)):
            a = mulq(a, m)
    for m, e in factors.items():
        for _ in range(max(0, -e)):
            a = divq(a, m)
    return a

@cache
def parts(n, cap):
    if n == 0:
        return ((),)
    return tuple((j,) + x for j in range(min(n, cap), 0, -1)
                 for x in parts(n-j, j))

@cache
def row(n, k):
    # Lemma 3.6 and Schur Cauchy: [n]! times principal specialization.
    out = {}
    for x in parts(n, n):
        if len(x) > k:
            continue
        p = x + (0,) * (k-len(x))
        f = Counter(range(1, n+1))
        for i in range(k):
            for j in range(i+1, k):
                f[p[i]-p[j]+j-i] += 1
                f[j-i] -= 1
        out[x] = [0] * sum(i*v for i, v in enumerate(x)) + scale([1], f)
    return out

@cache
def strips(x, t):
    groups = [(v, len(tuple(g))) for v, g in groupby(x)]
    out = []
    for inc in product(*(range(min(t, m)+1) for _, m in groups)):
        left = t - sum(inc)
        if left < 0:
            continue
        y = ()
        for (v, m), b in zip(groups, inc):
            y += (v+1,)*b + (v,)*(m-b)
        out.append(y + (1,)*left)
    return tuple(out)

def times_e(schurs, t):
    out = {}
    for x, p in schurs.items():
        for y in strips(x, t):
            out[y] = combine(out.get(y, []), p)
    return out

def hook_chain(n, last, k):
    cur = row(n, k)
    for s in range(1, last+1):
        r = n-s
        z = times_e(row(r, k), s)
        f = Counter([r+k*s] + [k*j for j in range(1, s+1)])
        nxt = {}
        for x in z.keys() | cur.keys():
            a = scale(z.get(x, []), f)
            b = mulq(cur.get(x, []), k*s)
            p = divq(combine(a, b, -1), r)  # normalized (4.6)
            if p:
                nxt[x] = p
        prev, cur = cur, nxt
    return prev, cur

def cell(x, i, j, k):
    a = x[i]-1-j
    l = sum(w > j for w in x[i+1:])
    return a+k*(l+1), a+1+k*l

def D(x, k):
    return Counter(cell(x, i, j, k)[0] for i, w in enumerate(x)
                   for j in range(w))

def psi(h, y, k):
    # Vertical one-box Pieri: product of b_y(c)/b_h(c)
    # over old cells in the added column outside the added row.
    i, = [i for i, v in enumerate(y) if i == len(h) or v != h[i]]
    j = y[i]-1
    f = Counter()
    for u, w in enumerate(h):
        if u != i and w > j:
            num, den = cell(y, u, j, k)
            oldnum, oldden = cell(h, u, j, k)
            f.update([num, oldden])
            f.subtract([den, oldnum])
    return f

def scan(r, s, k):
    n = r+s+1
    h = (r,) + (1,)*s
    U = (r+1,) + (1,)*s
    L = (r,) + (1,)*(s+1)
    mu = (r, 2) + (1,)*(s-1)
    _, parent = hook_chain(n-1, s, k)
    upper, lower = hook_chain(n, s+1, k)
    terms = [times_e(parent, 1), upper, lower]

    # D_mu/psi_mu times (e1*C_h/D_h - psi_U*C_U/D_U - psi_L*C_L/D_L).
    ratios = []
    for x in (h, U, L):
        f = D(mu, k)
        f.subtract(psi(h, mu, k))
        f.subtract(D(x, k))
        if x != h:
            f.update(psi(h, x, k))
        ratios.append(f)
    keys = set().union(*ratios)
    den = Counter({m: max(0, *(-f[m] for f in ratios)) for m in keys})
    for f in ratios:
        f.update(den)
        assert all(e >= 0 for e in f.values())
    invden = {m: -e for m, e in den.items()}
    diag = scale([1], D(mu, k))
    H = len(diag)-1
    dominated = nz = overlap = positive = negative = zero = gaps = 0
    first = checkpoint = None
    checkshape = (r-1, 2) + (1,)*s
    for x in parts(n, n):
        a, b, c = [scale(t.get(x, []), f) for t, f in zip(terms, ratios)]
        p = scale(combine(combine(a, b, -1), c, -1), invden)
        dom = all(sum(x[:i]) <= sum(mu[:i]) for i in range(1, len(x)+1))
        if not dom:
            assert not p, ("dominance", mu, x)
            continue
        dominated += 1
        overlap += bool(b and c)
        if x == mu:
            assert p == diag
        assert len(p) <= H+1
        q = p + [0]*(H+1-len(p))
        assert q == q[::-1] and q[0] == int(x == mu)
        nz += bool(p)
        if p:
            lo = next(i for i, v in enumerate(p) if v)
            gaps += p[lo:].count(0)
        if x == checkshape:
            checkpoint = (x, H//2, q[H//2], bool(b and c))
        for d, v in enumerate(q):
            if v < 0:
                negative += 1
                if first is None:
                    first = (mu, x, k, d, v)
            elif v > 0:
                positive += 1
            else:
                zero += 1
    assert positive + negative + zero == dominated*(H+1)
    print("r,s,k", (r,s,k), "H", H, "dom/nonzero/bothHooks",
          (dominated,nz,overlap), "positive/zero/negative",
          (positive,zero,negative), "interiorZeros", gaps,
          "checkpoint(lambda,d,value,bothHooks)", checkpoint,
          "firstNegative", first, flush=True)

for r, s in [(8,6), (10,7), (12,8)]:
    for k in (3,4,5):
        scan(r,s,k)
```
