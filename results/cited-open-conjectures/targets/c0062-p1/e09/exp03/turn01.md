```python
from itertools import product, permutations, accumulate
from collections import Counter
from hashlib import sha256

delta = (2, 3, 2, 3, 2)
rho = (5, 4, 3, 2, 1, 0)
box = list(product(*(range(d + 1) for d in delta)))
assert len(box) == 432

def trim(a):
    while a and not a[-1]:
        a.pop()
    return tuple(a)

def addshift(out, p, shift, scale):
    if p and scale:
        assert shift >= 0
        if len(out) < shift + len(p):
            out.extend([0] * (shift + len(p) - len(out)))
        for j, v in enumerate(p, shift):
            out[j] += scale * v

def exact_div(p, den):
    den = sorted((i, a) for i, a in den.items() if a)
    degree, lead = den[-1]
    assert abs(lead) == 1
    r = list(p)
    q = [0] * max(0, len(r) - degree)
    for i in reversed(range(len(q))):
        q[i] = c = r[i + degree] * lead
        if c:
            for j, a in den:
                r[i + j] -= c * a
    assert not any(r), "nonzero polynomial remainder"
    return trim(q)

def deficit(a, b):
    return tuple(accumulate(x - y for x, y in zip(a, b)))[:-1]

# Multiply the eigenrelation by W=det(x_i^rho_j).
# W with x_i replaced by t*x_i has alternant term sgn(p)*t^p_i*x^p.
perms = []
for p in permutations(rho):
    h = deficit(rho, p)
    if p != rho and all(x <= y for x, y in zip(h, delta)):
        sign = (-1)**sum(p[i] < p[j] for i in range(6) for j in range(i+1, 6))
        perms.append((h, p, sign))
pred = {b: [(tuple(x-y for x, y in zip(b, h)), p, sign)
            for h, p, sign in perms if all(x >= y for x, y in zip(b, h))]
        for b in box}

def test(m, k):
    lam = (2*m+1, 2*m, m+1, m, 1, 0)
    mu = (2*m-1, 2*m-1, m+2, m-1, 2, 2)
    assert deficit(lam, mu) == delta
    wt = {b: tuple(x + left - right for x, left, right in
                   zip(lam, (0,) + b, b + (0,))) for b in box}
    H = (1,)
    for i, row in enumerate(lam):
        for j in range(1, row+1):
            h = k*(row-j) + sum(r >= j for r in lam[i+1:]) + 1
            v = []
            for shift in range(h):
                addshift(v, H, shift, 1)
            H = trim(v)

    E = Counter(k*x + r for x, r in zip(lam, rho))
    F = {}
    for b in box:
        w = wt[b]
        u = tuple(sorted(w, reverse=True))
        c = deficit(lam, u)
        if min(u) < 0 or min(c) < 0:
            F[b] = ()
        elif not any(b):
            F[b] = H
        elif w != u:
            assert c < b
            F[b] = F[c]
        else:
            v = []
            for g, p, sign in pred[b]:
                if not F[g]:
                    continue
                a = Counter(k*x + r for x, r in zip(wt[g], p))
                a.subtract(E)
                for shift, scale in a.items():
                    addshift(v, F[g], shift, sign * scale)
            den = E.copy()
            den.subtract(k*x + r for x, r in zip(w, rho))
            F[b] = exact_div(trim(v), den)

    # Check the uncleared monomial data against the cleared eigenrelation
    # at t=2 on ALL slots, including those populated by symmetry or zero.
    V = {b: sum(v << i for i, v in enumerate(f)) for b, f in F.items()}
    eigen2 = sum(1 << (k*x+r) for x, r in zip(lam, rho))
    for b in box:
        lhs = 0
        for g, p, s in [(b, rho, 1)] + pred[b]:
            if V[g]:
                lhs += s * V[g] * (sum(1 << (k*x+r) for x, r in zip(wt[g], p)) - eigen2)
        assert lhs == 0

    # Apply each signed Hall-Littlewood factor (1-y)/(1-t*y) exactly.
    for i in range(5):
        for j in range(i+1, 6):
            new = {}
            for b in box:
                if min(b[i:j]) == 0:
                    new[b] = F[b]
                else:
                    g = tuple(x - int(i <= r < j) for r, x in enumerate(b))
                    v = list(F[b])
                    addshift(v, F[g], 0, -1)
                    addshift(v, new[g], 1, 1)
                    new[b] = trim(v)
            F = new
    f = F[delta]
    D = k*sum(x*(x-1)//2 for x in lam) + sum(i*x for i, x in enumerate(mu))
    assert len(f) == D+1 and f[-1] == 1
    lo = next(i for i, v in enumerate(f) if v)
    neg = [(i, v) for i, v in enumerate(f) if v < 0]
    print(dict(m=m, k=k, support_ends=(lo,D), positives=sum(v>0 for v in f),
               internal_zeros=f[lo:].count(0), negatives=neg,
               first=f[lo:lo+4], last=f[-4:],
               peak=(f.index(max(f)), max(f)), C_at_1=sum(f),
               sha256=sha256(",".join(map(str,f)).encode()).hexdigest()), flush=True)

for m, k in product((3,4), (2,3)):
    test(m,k)
```
