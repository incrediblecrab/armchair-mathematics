```python
from collections import Counter, defaultdict
from itertools import permutations, product

delta = (3, 2, 1, 0)
alternant = [
    (v, (-1)**sum(v[i] < v[j] for i in range(4) for j in range(i+1, 4)))
    for v in permutations(delta)
]

def trim(p):
    while p and p[-1] == 0:
        p.pop()
    return p

def add_shift(out, p, shift, scale):
    if not scale or not p:
        return
    if len(out) < shift + len(p):
        out.extend([0] * (shift + len(p) - len(out)))
    for j, c in enumerate(p, shift):
        out[j] += scale * c

def cell_product(mu, k):
    p = [1]
    for i, row in enumerate(mu):
        for j in range(1, row+1):
            leg = sum(r >= j for r in mu[i+1:])
            h = row - j + k*(leg+1)
            out, window = [], 0
            for d in range(len(p)+h-1):
                if d < len(p):
                    window += p[d]
                if d >= h:
                    window -= p[d-h]
                out.append(window)
            p = out
    return p

def exact_div(num, den):
    trim(num)
    terms = [(d,c) for d,c in den.items() if c]
    h, lc = max(terms)
    assert abs(lc) == 1
    quotient = [0] * max(0, len(num)-h)
    for i in range(len(quotient)-1, -1, -1):
        c = num[i+h] * lc
        quotient[i] = c
        if c:
            for d, v in terms:
                num[i+d] -= c*v
    assert not any(num), "nonzero polynomial remainder"
    return trim(quotient)

def compute(a, k):
    mu = (4*a, 3*a, 2*a, a)
    lam = (4*a-2, 3*a-1, 2*a+1, a+2)
    interval = set()
    for b,c,d in product(range(3), range(4), range(3)):
        s = (mu[0]-b, mu[1]+b-c, mu[2]+c-d, mu[3]+d)
        if all(s[i] >= s[i+1] for i in range(3)):
            interval.add(s)
    order = sorted(interval, reverse=True)
    assert (order[0], order[-1]) == (mu, lam)
    def eigen(s):
        return Counter(s[i] + k*delta[i] for i in range(4))
    E = eigen(mu)
    U = {mu: cell_product(mu, k)}  # normalized monomial coefficients
    for s in order[1:]:
        A, B = defaultdict(Counter), Counter()
        for v, sign in alternant:
            g = tuple(s[i]+delta[i]-v[i] for i in range(4))
            r = tuple(sorted(g, reverse=True))
            if r not in interval:
                continue
            B[r] += sign
            for i in range(4):
                A[r][g[i]+k*v[i]] += sign
        assert B[s] == 1 and A[s] == eigen(s)
        num = []
        for r, entry in A.items():
            if r == s:
                continue
            assert r in U
            for d, mult in E.items():
                entry[d] -= B[r]*mult
            for d, v in entry.items():
                add_shift(num, U[r], d, v)
        den = E.copy()
        den.subtract(eigen(s))
        U[s] = exact_div(num, den)
    f = []
    for r, mult in B.items():  # final row of Delta at lambda+delta
        add_shift(f, U[r], 0, mult)
    return len(interval), trim(f), len(U[mu])-1

print("a k interval | nonzero degree range | first 4 coefficients from valuation | internal zeros | negatives | reciprocal about cell-product midpoint")
for a, k in product(range(2, 9), (2,3,4)):
    size, f, D = compute(a, k)
    if not f:
        print(a, k, size, "identically zero", flush=True)
        continue
    lo = next(i for i,c in enumerate(f) if c)
    hi = len(f)-1
    neg = [(d,c) for d,c in enumerate(f) if c < 0]
    print(a, k, size, (lo,hi), f[lo:lo+4], f[lo:].count(0), len(neg),
          lo+hi == D and f[lo:] == f[lo:][::-1], flush=True)
    if neg:
        print("CERTIFICATE (a,k,d,coefficient):", (a,k,*neg[0]), flush=True)
```
