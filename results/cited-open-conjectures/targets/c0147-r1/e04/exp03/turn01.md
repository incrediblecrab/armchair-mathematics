```python
from collections import Counter
from functools import cache

D = 32
ONE = (1,) + (0,) * D
ZERO = (0,) * (D + 1)

def mul(a, b):
    if a == ONE or b == ZERO:
        return b
    if b == ONE or a == ZERO:
        return a
    c = [0] * (D + 1)
    for i, x in enumerate(a):
        if x:
            for j in range(D + 1 - i):
                c[i + j] += x * b[j]
    return tuple(c)

def factors(exps):
    """Truncated product of (1-q^e)^m, allowing negative m."""
    a = list(ONE)
    for e, m in exps.items():
        assert e > 0
        if e > D:
            continue
        for _ in range(max(m, 0)):
            for d in range(D, e - 1, -1):
                a[d] -= a[d-e]
        for _ in range(max(-m, 0)):
            for d in range(e, D + 1):
                a[d] += a[d-e]
    return tuple(a)

def scan(r, k):
    mu = [0] * r
    for i in range(r-1, 0, -1):
        mu[i-1] = mu[i] + 2 + i % 2
    mu = tuple(mu)
    lam = (mu[0]-1,) + mu[1:-1] + (1,)

    @cache
    def heights(s):
        return (0,) + tuple(sum(w >= j for w in s)
                            for j in range(1, max(s, default=0)+1))

    @cache
    def psi(inner, outer):
        b = inner + (0,)
        if not all(outer[i] >= b[i] >= (outer[i+1] if i+1 < len(b) else 0)
                   for i in range(len(b))):
            return ZERO
        # P-branching: b_inner(c)/b_outer(c) in changed rows, unchanged columns.
        hi, ho = heights(inner), heights(outer)
        exps = Counter()
        for i, w in enumerate(inner):
            if w == outer[i]:
                continue
            for j in range(1, w+1):
                if hi[j] != ho[j]:
                    continue
                leg = hi[j] - i - 1
                a, A = w-j, outer[i]-j
                exps[a+k*(leg+1)] += 1
                exps[a+1+k*leg] -= 1
                exps[A+k*(leg+1)] -= 1
                exps[A+1+k*leg] += 1
        return factors(exps)

    @cache
    def states(j, deficit):
        s = mu[:j]
        if not deficit:
            return (s,)
        return tuple(s[:i] + (w-1,) + s[i+1:] for i, w in enumerate(s)
                     if w > (s[i+1] if i+1 < j else 0))

    @cache
    def layer(j, mask):
        if not j:
            return {(): ONE}
        prev = layer(j-1, mask & ((1 << (j-1)) - 1))
        deficit = int(j < r and not ((mask >> (j-1)) & 1))
        out = {}
        for s in states(j, deficit):
            terms = [mul(p, psi(v, s)) for v, p in prev.items()]
            out[s] = tuple(map(sum, zip(*terms)))
        return out

    h_exps = Counter({1: -sum(mu)})
    hm = heights(mu)
    for i, w in enumerate(mu):
        for j in range(1, w+1):
            h_exps[w-j+k*(hm[j]-i)] += 1
    H = factors(h_exps)

    halves = [[0] * (D+1) for _ in range(2)]
    nm = 0
    for mask in range(1 << (r-1)):
        if mask & (mask << 1):
            continue
        nm += 1
        beta = list(lam)
        for i in range(r-1):
            if mask & (1 << i):
                beta[i] += 1
                beta[i+1] -= 1
        assert all(sum(mu[:j])-sum(beta[:j]) ==
                   int(j < r and not (mask & (1 << (j-1))))
                   for j in range(1, r+1))
        v = layer(r, mask)[mu]
        half = halves[mask.bit_count() % 2]
        for d, x in enumerate(v):
            half[d] += x
    even, odd = (mul(H, tuple(v)) for v in halves)
    C = tuple(e-o for e, o in zip(even, odd))
    assert C[:2] == (0, 1), (mu, lam, k, C[:2])
    neg = [(d, x, even[d], odd[d]) for d, x in enumerate(C) if x < 0]
    print(f"r={r} k={k} n={sum(mu)} matchings={nm} "
          f"C[0:5]={C[:5]} C[32]={C[32]} "
          f"strictly_increasing={all(x<y for x,y in zip(C,C[1:]))} "
          f"signs(+/0/-)={(sum(x>0 for x in C), C.count(0), len(neg))}")
    if neg:
        print("WITNESS mu,lambda,k; (d,C_d,even_d,odd_d):", mu, lam, k, neg)
    if (r,k) in ((6,2), (10,5)):
        print("signed totals", mu, lam, [(d,even[d],odd[d]) for d in (0,1,2,32)])
    return C

results = {(r,k): scan(r,k) for r in range(6,11) for k in (2,3,5)}
flat = [x for c in results.values() for x in c]
print("global (+,0,-):", sum(x>0 for x in flat), flat.count(0), sum(x<0 for x in flat))
```
