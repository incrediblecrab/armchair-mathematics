```python
from collections import Counter
from functools import cache
from itertools import accumulate, combinations
import numpy as np

N = 161
ZERO = np.zeros(N, dtype=object)
ONE = ZERO.copy()
ONE[0] = 1

def partitions(n, cap, rows):
    if rows == 0:
        if n == 0:
            yield ()
        return
    for a in range(min(n, cap) + 1):
        if n - a <= (rows - 1) * a:
            for tail in partitions(n - a, a, rows - 1):
                yield (a,) + tail

@cache
def dominates(a, b):
    return all(x >= y for x, y in zip(accumulate(a), accumulate(b)))

@cache
def columns(a):
    return tuple(sum(w >= j for w in a) for j in range(1, max(a) + 1))

@cache
def top(cols):
    return tuple(sum(r >= i for r in cols) for i in range(1, 6))

@cache
def predecessors(s, r):
    out = []
    for rows in combinations([i for i in range(5) if s[i]], r):
        p = tuple(w - (i in rows) for i, w in enumerate(s))
        if all(x >= y for x, y in zip(p, p[1:])):
            out.append(p)
    return tuple(out)

def leg(s, i, j):
    return sum(w >= j for w in s[i+1:])

def factors(c):
    return tuple(sorted((d, m) for d, m in c.items() if m))

@cache
def pieri(p, s, k):
    # Return exponents of factors (1-t^d); k=0 denotes q=0, not q=t^0.
    added = Counter(s[i] for i in range(5) if s[i] != p[i])
    c = Counter()
    if k == 0:
        for j, r in added.items():
            mult = s.count(j)
            for u in range(1, r + 1):
                c[mult - u + 1] += 1
                c[u] -= 1
    else:
        # b_s(x)/b_p(x) over changed columns minus changed rows.
        for i in range(5):
            if s[i] != p[i]:
                continue
            for j in added:
                if j <= s[i]:
                    for shape, sign in ((s, 1), (p, -1)):
                        a, l = shape[i] - j, leg(shape, i, j)
                        c[k*a + l + 1] += sign
                        c[k*(a + 1) + l] -= sign
    return factors(c)

def apply_factors(x, fs):
    if not fs:
        return x
    y = x.copy()
    for d, m in fs:
        assert d > 0
        if d >= N:
            continue
        if m > 0:
            for _ in range(m):
                y[d:] = y[d:] - y[:-d]
        else:
            for _ in range(-m):
                # (1-z)^(-1) = (1+z)(1+z^2)(1+z^4)... modulo t^N.
                h = d
                while h < N:
                    y[h:] = y[h:] + y[:-h]
                    h *= 2
    return y

@cache
def E(cols, s, k):
    if not dominates(top(cols), s):
        return ZERO
    if not cols:
        assert not any(s)
        return ONE
    ans = ZERO.copy()
    for p in predecessors(s, cols[-1]):
        prev = E(cols[:-1], p, k)
        if prev is not ZERO:
            ans += apply_factors(prev, pieri(p, s, k))
    return ans

def compute(lam, mu, k):
    lam = lam + (0,) * (5 - len(lam))
    interval = sorted(s for s in partitions(sum(lam), lam[0], 5)
                      if dominates(lam, s) and dominates(s, mu))
    v = {}
    for nu in interval:
        cols = columns(nu)
        assert np.array_equal(E(cols, nu, k), ONE)
        y = E(cols, mu, 0).copy()
        for s, vs in v.items():
            if dominates(nu, s):
                y -= np.convolve(E(cols, s, k), vs)[:N]
        v[nu] = y

    hooks = Counter()
    for i, w in enumerate(lam):
        for j in range(1, w + 1):
            hooks[k*(w-j) + leg(lam, i, j) + 1] += 1
            hooks[1] -= 1
    a = apply_factors(v[lam], factors(hooks)).tolist()
    nz = [d for d, x in enumerate(a) if x]
    lo, hi = min(nz), max(nz)
    U = k*sum(w*(w-1)//2 for w in lam) + sum(i*w for i,w in enumerate(mu))
    print("lambda, mu, k:", lam, mu, k, "| interval size:", len(interval))
    print("tested 0..160; nonzero endpoints:", (lo, hi), "degree bound:", U,
          "nonzero count:", len(nz), "internal zeros:", [d for d in range(lo, hi+1) if not a[d]])
    print("negative (degree, coefficient):", [(d,x) for d,x in enumerate(a) if x < 0])
    print("first five:", a[lo:lo+5], "last five:", a[hi-4:hi+1],
          "peak (degree,value):", (a.index(max(a)), max(a)), "sum:", sum(a), flush=True)
    E.cache_clear()
    pieri.cache_clear()

for lam, mu in [((6,4,4,1), (5,4,3,2,1)), ((7,5,5,2), (5,4,4,3,3))]:
    for k in (2,3):
        compute(lam, mu, k)
```
