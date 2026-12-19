```python
from functools import cache
from collections import Counter
from itertools import combinations, combinations_with_replacement
import numpy as np

@cache
def parts(n, cap=None):
    if n == 0:
        return ((),)
    cap = min(n, n if cap is None else cap)
    return tuple((a,) + b for a in range(cap, 0, -1) for b in parts(n-a, a))

def first(p):
    return p[0] if p else 0

def interlaces(a, b):
    return len(b) <= len(a) and all(
        a[i] >= (b[i] if i < len(b) else 0) >= (a[i+1] if i+1 < len(a) else 0)
        for i in range(len(a)))

def leg(a, i, j):
    return sum(row >= j for row in a[i+1:])

def factors(positive, negative):
    c = Counter(positive)
    c.subtract(negative)
    return tuple(sorted((a, e) for a, e in c.items() if e))

@cache
def hooks(k, a):
    g, e = [], []
    for i, row in enumerate(a):
        for j in range(1, row+1):
            l = leg(a, i, j)
            g.append(row-j + k*(l+1))
            e.append(row-j+1 + k*l)
    return tuple(g), tuple(e)

@cache
def psi(k, a, b):
    # Horizontal-strip P branching: product b_b(c)/b_a(c) on R minus C.
    assert interlaces(a, b)
    bpad = b + (0,)*(len(a)-len(b))
    cols = {j for row, old in zip(a, bpad) for j in range(old+1, row+1)}
    pos, neg = [], []
    for i, old in enumerate(b):
        if old == a[i]:
            continue
        for j in range(1, old+1):
            if j in cols:
                continue
            la, lb = leg(a, i, j), leg(b, i, j)
            pos.extend((old-j+k*(lb+1), a[i]-j+1+k*la))
            neg.extend((old-j+1+k*lb, a[i]-j+k*(la+1)))
    return factors(pos, neg)

def apply(v, fac):
    # Exact in Z[[q]]/(q^len(v)); no modular reconstruction or rounding.
    if not fac:
        return v
    w = v.copy()
    for a, e in fac:
        if a >= len(w):
            continue
        for _ in range(max(e, 0)):
            w[a:] -= w[:-a]
        for _ in range(max(-e, 0)):
            t = len(w)//a*a
            w[:t] = np.cumsum(w[:t].reshape(-1, a), axis=0).ravel()
            if t < len(w):
                w[t:] += w[t-a:t-a+len(w)-t]
    return w

@cache
def skew_jt(a, b):
    # h-basis coefficients of s_{a/b} by skew Jacobi-Trudi.
    while b and a[0] == b[0]:
        a, b = a[1:], b[1:]
    l = len(a)
    n = sum(a)-sum(b)
    b = b + (0,)*(l-len(b))
    terms = Counter()
    def rec(i, mask, left, h, sign):
        if i == l:
            assert left == 0
            terms[tuple(sorted(h, reverse=True))] += sign
            return
        for j in range(l):
            if (mask >> j) & 1:
                continue
            d = a[i]-b[j]-i+j
            if 0 <= d <= left:
                inv = (mask >> (j+1)).bit_count()
                rec(i+1, mask | (1 << j), left-d, h+((d,) if d else ()),
                    -sign if inv % 2 else sign)
    rec(0, 0, n, (), 1)
    return tuple(sorted((p, v) for p, v in terms.items() if v))

def top_shapes(k, m, h):
    # s_nu(A) = det(A)^m s_delta(A^{-1}), |delta| <= 2.
    for delta in parts(h):
        if len(delta) > k or first(delta) > m:
            continue
        pad = delta+(0,)*(k-len(delta))
        nu = tuple(m-x for x in reversed(pad) if m-x)
        if not h:
            inds = [()]
        elif h == 1:
            inds = [(i,) for i in range(k)]
        elif delta == (2,):
            inds = combinations_with_replacement(range(k), 2)
        else:
            inds = combinations(range(k), 2)
        yield nu, Counter(m*k*(k-1)//2-sum(ix) for ix in inds)

def batch(k, m, seed=False):
    sizes = [3] if seed else range(6)  # |sigma| = 0,...,5
    N = k*m
    def degree(mu):
        return sum(hooks(k, mu)[0])-sum(mu)
    length = max(degree((N-2,)+p) for s in sizes for p in parts(s+2, N-2)) + 4
    zero = np.zeros(length, dtype=object)
    one = zero.copy()
    one[0] = 1

    @cache
    def mon(a, b):
        # [m_b] P_a from ordinary one-variable branching.
        if a == b:
            return one
        if not b or any(sum(a[:i]) < sum(b[:i]) for i in range(1, len(b)+1)):
            return zero
        v = zero.copy()
        for eta in parts(sum(b[1:])):
            if interlaces(a, eta):
                v += apply(mon(eta, b[1:]), psi(k, a, eta))
        return v

    @cache
    def tail(a, jt):
        # [P_a] s_skew[A X] = (G_a/E_a) <P_a,s_skew>_Hall
        # by (2.1); h_b and m_b are Hall-dual.
        v = zero.copy()
        for b, c in jt:
            v += c*mon(a, b)
        g, e = hooks(k, a)
        return apply(v, factors(g, e))

    stats = Counter()
    neg = []
    for s in sizes:
        for sigma in ([(2,1)] if seed else parts(s, m)):
            lam = (m,)*k + sigma
            previous = []
            for h in range(3):
                r = N-h
                pieces = [(skew_jt(lam, nu), shifts) for nu, shifts in top_shapes(k,m,h)]
                level = []
                for tau in parts(s+h, r):
                    if seed and h == 2 and tau != (3,2):
                        continue
                    mu = (r,)+tau
                    v = zero.copy()
                    for jt, shifts in pieces:
                        w = tail(tau, jt)
                        for d, c in shifts.items():
                            if d < length:
                                v[d:] += c*w[:length-d]
                    for alpha, w in previous:
                        if interlaces(alpha, tau):
                            v -= apply(w, psi(k, alpha, tau))
                    if h < 2:
                        level.append((mu, v))
                        continue
                    g, e = hooks(k, mu)
                    f = apply(v, factors(e, (1,)*sum(mu)))
                    D = degree(mu)
                    assert not any(f[D+1:]), (k, mu, lam, "degree")
                    assert np.array_equal(f[:D+1], f[D::-1]), (k, mu, lam, "reciprocity")
                    if mu == lam:
                        assert np.array_equal(f, apply(one, factors(g, (1,)*sum(mu))))
                    low = f[:D//2+1].tolist()
                    support = [i for i in range(D+1) if f[i]]
                    stats['pairs'] += 1
                    stats['zero'] += int(not support)
                    stats['half_entries'] += len(low)
                    stats['half_positive'] += sum(x > 0 for x in low)
                    stats['half_negative'] += sum(x < 0 for x in low)
                    if support:
                        stats['gapped'] += int(len(support) != support[-1]-support[0]+1)
                    if min(low) < 0:
                        d = next(i for i, x in enumerate(low) if x < 0)
                        neg.append((mu, lam, k, d, low[d]))
                    if seed:
                        print("SEED", mu, lam, "k", k, "D", D, "support",
                              (support[0], support[-1]) if support else (), "F(1)", sum(f),
                              "coefficients 0..D/2", low, flush=True)
                previous.extend(level)
    mon.cache_clear()
    tail.cache_clear()
    return stats, neg

batch(3, 4, True)
total = Counter()
for k in (2, 3, 4):
    by_k = Counter()
    for m in range(2, 7):
        st, neg = batch(k, m)
        by_k.update(st)
        print("batch", k, m, dict(st), "negatives", neg[:5], flush=True)
    total.update(by_k)
    print("slope", k, dict(by_k), flush=True)
print("TOTAL", dict(total), flush=True)
```
