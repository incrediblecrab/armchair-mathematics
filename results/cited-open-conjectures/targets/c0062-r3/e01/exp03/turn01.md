```python
from collections import Counter
from functools import cache
from itertools import product
from math import comb

# Dense integer polynomials, constant coefficient first.
def trim(p):
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p

def add_at(p, f, d):
    if len(p) < d + len(f):
        p.extend([0] * (d + len(f) - len(p)))
    for i, x in enumerate(f, d):
        p[i] += x

def mul(f, g):
    p = [0] * (len(f) + len(g) - 1)
    for i, x in enumerate(f):
        if x:
            for j, y in enumerate(g):
                p[i+j] += x*y
    return trim(p)

def binmul(p, e):
    assert e > 0
    q = p + [0]*e
    for i, x in enumerate(p):
        q[i+e] -= x
    return q

def bindiv(p, e):
    # Exact polynomial division by 1-t^e, not power-series truncation.
    if p == [0]:
        return [0]
    q = p[:]
    for i in range(e, len(q)):
        q[i] += q[i-e]
    assert len(q) > e and not any(q[-e:]), ("inexact division", e)
    return trim(q[:-e])

@cache
def tfact(n):
    p = [1]
    for i in range(2, n+1):
        p = mul(p, [1]*i)
    return p

def nstat(S):
    return sum(i*w for i, w in enumerate(S))

@cache
def strips(S, j):
    gaps = [w-v for w, v in zip(S, S[1:] + (0,))]
    out = []
    for h in product(*(range(min(g, j)+1) for g in gaps)):
        s = sum(h)
        if 1 <= s <= j:
            U = tuple(w-v for w, v in zip(S, h) if w > v)
            out.append((s, U))
    return out

@cache
def weight(S, U, k):
    # Integral-form branching weight (c_S/c_U)*psi_{S/U} at (t,t^k).
    # In changed rows outside changed columns, b_U/b_S replaces
    # the ordinary hooks in c_S/c_U by the primed hooks.
    V = U + (0,)*(len(S)-len(U))
    cols = {c for u, w in zip(V, S) for c in range(u, w)}
    v = Counter()
    for i, (w, u) in enumerate(zip(S, V)):
        for c in range(w):
            prime = w != u and c not in cols
            for shape, sign in ((S, 1), (V, -1)):
                if shape[i] <= c:
                    continue
                arm = shape[i]-1-c
                leg = sum(w2 > c for w2 in shape[i+1:])
                e = arm+1+k*leg if prime else arm+k*(leg+1)
                v[e] += sign
    return v

def paths(S, j, k):
    # A_j(S) from Y+zY=(Y+qzY)+z. The empty strip is moved
    # to the left, giving denominator 1-q^j whenever j>0.
    if j == 0:
        yield k*nstat(S), Counter()
        return
    for s, U in strips(S, j):
        w = weight(S, U, k)
        for d, v in paths(U, j-s, k):
            v = v.copy()
            v.update(w)
            v[k*j] -= 1
            yield d+k*(j-s), v

def collapse(terms):
    # Each path is t^d * product_e (1-t^e)^v[e].
    terms = list(terms)
    keys = sorted({e for _, v in terms for e, h in v.items() if h})
    common = {e: min(v[e] for _, v in terms) for e in keys}
    total = [0]
    for d, v in terms:
        p = [1]
        for e in keys:
            for _ in range(v[e]-common[e]):
                p = binmul(p, e)
        add_at(total, p, d)
    total = trim(total)
    for e, h in common.items():
        for _ in range(h):
            total = binmul(total, e)
    for e, h in common.items():
        for _ in range(-h):
            total = bindiv(total, e)
    return total

def F(n, r, j):
    # Equation (7.2), including its sign and t shift.
    s, m = n-2*r, r-j
    p = [1]
    for i in range(1, m+1):
        p = binmul(p, s+i)
    for i in range(1, m+1):
        p = bindiv(p, i)
    p = bindiv(binmul(p, n-2*j), s+m)
    return [0]*(m*(m-1)//2) + [(-1)**m*x for x in p]

for a in (5, 6, 7):
    S = tuple(range(a, 0, -1))  # S=lambda'=lambda.
    n = sum(S)
    for k in (2, 3):
        A = [collapse(paths(S, j, k)) for j in range(4)]
        assert A[0] == [0]*(k*nstat(S)) + [1]
        # Independent check: minus the linear u coefficient in §2.6
        # equals A_1 since only p_1 changes to first order.
        check = [0]
        for i, w in enumerate(S):
            for c in range(w):
                add_at(check, [1], k*(nstat(S)-i)+c)
        assert A[1] == check
        for r in (0, 2, 3):
            # b_mu/(1-t)^n = [r]_t! [n-2r]_t! / (1-t)^r.
            scale = mul(tfact(r), tfact(n-2*r))
            parts = [mul(scale, mul(F(n, r, j), A[j])) for j in range(r+1)]
            entry = [0]
            for p in parts:
                add_at(entry, p, 0)
            entry = trim(entry)
            for _ in range(r):
                entry = bindiv(entry, 1)
            if r == 0:
                assert entry == [0]*(k*nstat(S)) + tfact(n)
                print("column OK: a,k,shift,degree =", a, k, k*nstat(S), len(entry)-1)
                continue
            lo = next(i for i, x in enumerate(entry) if x)
            hi = len(entry)-1
            neg = [i for i, x in enumerate(entry) if x < 0]
            print("a,k,r =", (a,k,r), "support hull =", (lo,hi),
                  "interior zeros =", entry[lo:].count(0), "negative count =", len(neg),
                  "endpoint coefficients =", (entry[lo],entry[hi]),
                  "minimum on hull =", min(entry[lo:]), flush=True)
            if neg or (a,k,r) == (7,3,3):
                d = neg[0] if neg else hi
                values = [sum(x*comb(d-i+r-1, r-1) for i, x in enumerate(p[:d+1]))
                          for p in parts]
                assert sum(values) == entry[d]
                print("signed (7.2) contributions: a,k,r,d =", (a,k,r,d),
                      "terms =", values, "sum =", sum(values), flush=True)
```
