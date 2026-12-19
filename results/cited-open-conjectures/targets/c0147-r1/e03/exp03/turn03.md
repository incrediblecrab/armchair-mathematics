```python
from functools import cache
from collections import Counter
from itertools import accumulate
from math import factorial, prod

@cache
def parts(n, cap):
    if n == 0:
        return ((),)
    return tuple((r,) + s for r in range(min(n, cap), 0, -1)
                 for s in parts(n-r, r))

@cache
def chi(lam, rho):
    # Schur-to-power-sum characters, by border-strip removal on beta numbers.
    if not rho:
        return int(not lam)
    r, rest = rho[0], rho[1:]
    L = len(lam)
    beads = tuple(x+L-1-i for i, x in enumerate(lam))
    ans = 0
    for v in beads:
        u = v-r
        if u < 0 or u in beads:
            continue
        moved = sorted((u if x == v else x for x in beads), reverse=True)
        s = tuple(y for i, x in enumerate(moved) if (y := x-L+1+i))
        ans += (-1)**sum(u < x < v for x in beads) * chi(s, rest)
    return ans

def hook_indices(shape, k):
    return [r-j+k*(1+sum(s >= j for s in shape[i+1:]))
            for i, r in enumerate(shape) for j in range(1, r+1)]

def mult_qint(p, m, D):
    assert m >= 1
    pref = [0, *accumulate(p)]
    return [pref[d+1]-pref[max(0, d+1-m)] for d in range(D+1)]

def from_gram(mu, lam, k, D):
    n = sum(mu)
    nf = factorial(n)
    rho = parts(n, n)
    lower = [s for s in rho if s != mu and
             all(x <= y for x, y in zip(accumulate(s+(0,)*n), accumulate(mu+(0,)*n)))]
    assert lam in lower
    z = [prod(r**m * factorial(m) for r, m in Counter(h).items()) for h in rho]
    rows = [[chi(s, h) for h in rho] for s in lower]
    cols = list(zip(*rows))
    weighted = [[v*(nf//zh) for v, zh in zip(row, z)] for row in rows]
    W = []
    for h in rho:
        p = [1]+[0]*D
        for r in h:
            for d in range(D, r-1, -1):
                p[d] -= p[d-r]
            for d in range(k*r, D+1):
                p[d] += p[d-k*r]
        W.append(p)
    # P_mu = s_mu + sum_{s<mu} X_s s_s.  Enforce (2.1) against each
    # lower Schur function. The constant Gram matrix is the identity.
    hist = [[chi(mu, h)] for h in rho]
    ans = [0]
    target = lower.index(lam)
    for d in range(1, D+1):
        err = [sum(v*w[d-j] for j, v in enumerate(vs)) for vs, w in zip(hist, W)]
        x = []
        for row in weighted:
            v, rem = divmod(-sum(c*t for c, t in zip(row, err)), nf)
            assert rem == 0
            x.append(v)
        ans.append(x[target])
        for vs, col in zip(hist, cols):
            vs.append(sum(c*t for c, t in zip(col, x)))
    for m in hook_indices(mu, k):
        ans = mult_qint(ans, m, D)
    return ans

def product_prediction(a, b, k, D):
    if k <= 2:
        return [0]*(D+1)
    # [2k]/[2] is a polynomial in q^2; all remaining factors are q-integers.
    p = [int(d >= 5 and (d-5) % 2 == 0 and d-5 < 2*k) for d in range(D+1)]
    f = [k-2, k-1, k-1, k, 2*k-1, 3*k, b+3*k-4, b+4*k-3, b-2, b-1,
         *range(k, k+b-4)]
    if a is not None:
        f += hook_indices((a,b,2,2,1), k)[:a]
    for m in f:
        p = mult_qint(p, m, D)
    return p

for a, b, k in [(None,4,1), (4,4,2), (4,4,3), (4,4,4), (5,5,5)]:
    head = () if a is None else (a,)
    mu, lam = head+(b,2,2,1), head+(b-2,)+(1,)*7
    D = sum(m-1 for m in hook_indices(mu, k))
    p = from_gram(mu, lam, k, D+5)
    pred = product_prediction(a, b, k, D+5)
    assert p == pred, (mu, k, next(d for d in range(D+6) if p[d] != pred[d]))
    nz = [d for d, v in enumerate(p) if v]
    print("Gram equals product:", mu, lam, k, "D =", D,
          "support =", (nz[0],nz[-1]) if nz else "empty",
          "value at 1 =", sum(p), flush=True)
```
