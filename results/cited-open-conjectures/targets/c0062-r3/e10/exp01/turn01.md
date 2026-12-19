```python
from collections import Counter
import numpy as np
from time import monotonic

start = monotonic()
one = np.array([1], dtype=object)

def bracket(p, a):
    """Multiply by 1+t+...+t^(a-1) in Z[t]."""
    assert a >= 1
    if a == 1:
        return p
    d = np.zeros(len(p) + a, dtype=object)
    d[:len(p)] = p
    d[a:] -= p
    return d[:-1].cumsum()

def combine(terms):
    lo = min(v for v, p in terms)
    hi = max(v + len(p) for v, p in terms)
    out = np.zeros(hi - lo, dtype=object)
    for v, p in terms:
        out[v-lo:v-lo+len(p)] += p
    return lo, out

def dense(terms):
    v, p = combine(terms)
    return np.concatenate((np.zeros(v, dtype=object), p))

def row(eta, k):
    # Standard-tableau row-Cauchy formula from the research log.
    # State: shape of ranks 1,...,i and row of rank i (zero-based).
    n, h = sum(eta), len(eta)
    first = (1,) + (0,) * (h-1)
    states = {first: {0: (0, one)}}
    for i in range(2, n+1):
        ke = k * (n-i+1)
        nxt = {}
        for b, ends in states.items():
            for r in range(h):
                c = b[r] + 1
                if c > eta[r] or (r and c > b[r-1]):
                    continue
                a = sum(x >= c-1 for x in b[r:]) if c > 1 else 0
                terms = []
                for p, (v, f) in ends.items():
                    g = bracket(f, a + ke*(b[p] == c-1)) if c > 1 else f
                    terms.append((v + ke*(p < r), g))
                new = b[:r] + (c,) + b[r+1:]
                nxt.setdefault(new, {})[r] = combine(terms)
        states = nxt
    v, f = combine(list(states[eta].values()))
    for m in Counter(eta).values():
        for a in range(2, m+1):
            f = bracket(f, a)
    return dense([(v, f)])

def divide_bracket(p, a):
    # (1-t)p=(1-t^a)f. Reconstruct p afterward to check exact division.
    z = np.zeros(len(p)+1, dtype=object)
    z[:-1] = p
    z[1:] -= p
    for r in range(min(a, len(z))):
        z[r::a] = z[r::a].cumsum()
    assert len(p) >= a and not any(z[len(p)-a+1:])
    f = z[:len(p)-a+1]
    assert np.array_equal(bracket(f, a), p)
    return f

for k in (1, 5):
    n = 6
    f = one
    g = one
    for a in range(1, n):
        f = bracket(f, k*a+1)
        g = bracket(g, a+1)
    assert np.array_equal(row((n,), k), f)
    assert np.array_equal(row((1,)*n, k), dense([(k*n*(n-1)//2, g)]))

stats = {}
def record(group, lam, mu, k, f):
    pos = np.flatnonzero(f > 0)
    neg = np.flatnonzero(f < 0)
    nz = np.flatnonzero(f != 0)
    U = k*sum(x*(x-1)//2 for x in lam) + sum(i*x for i,x in enumerate(mu))
    lo, hi = (int(nz[0]), int(nz[-1])) if len(nz) else (-1,-1)
    s = stats.setdefault(group, Counter())
    s.update(polynomials=1, positive=len(pos), negative=len(neg),
             zeros_through_U=U+1-len(nz), interior_zeros=hi-lo+1-len(nz),
             top_at_U=int(hi == U), endpoints_one=int(f[lo] == f[hi] == 1))
    if len(neg):
        d = int(neg[0])
        print("NEGATIVE", lam, mu, k, d, int(f[d]), flush=True)
    return lo, hi

def rectangle(w, h, k, maxj, group):
    mu = (w,)*h
    N = w*h
    prev = row(mu, k)
    for j in range(1, maxj+1):
        s = N-j
        nu = (w,)*(h-j) + (w-1,)*j
        z = bracket(row(nu, k), k*s+j)
        # [j]! {h choose j} = [h-j+1]...[h].
        for a in range(h-j+1, h+1):
            z = bracket(z, a)
        num = dense([(0, z), (0, -bracket(prev, j))])
        f = divide_bracket(num, k*s)
        lo, hi = record(group, (s,)+(1,)*j, mu, k, f)
        if (w,h,k,j) == (5,3,5,1):
            mid = (lo+hi)//2
            print("SEED", "support bounds", (lo,hi), "min on interval", min(f[lo:hi+1]),
                  "first 8", list(f[lo:lo+8]), "last 8", list(f[hi-7:hi+1]),
                  "middle", (mid, f[mid]), "C(1)", sum(f), flush=True)
        prev = f

rectangle(5,3,5,1,"wide")
for w in range(5,10):
    for h in (3,4):
        for k in (w-1,w,w+1):
            if (w,h,k) != (5,3,5):
                rectangle(w,h,k,1,"wide")
print("WIDE", dict(stats["wide"]), "seconds", round(monotonic()-start,1), flush=True)

for h in range(5,10):
    for k in (h-1,h,2*h+1):
        rectangle(3,h,k,h-2,"tall")
print("TALL", dict(stats["tall"]), "seconds", round(monotonic()-start,1), flush=True)

for m in (3,5,10,20):
    k, s, mu = 5, 3*m, (2*m,m,1)
    r0 = row(mu,k)
    terms = []
    for i,x in enumerate(mu):
        if i+1 < len(mu) and mu[i+1] == x:
            continue
        nu = tuple(y for y in mu[:i]+(x-1,)+mu[i+1:] if y)
        terms.append((0, bracket(row(nu,k), mu.count(x))))
    z = bracket(dense(terms), k*s+1)
    f = divide_bracket(dense([(0,z),(0,-r0)]), k*s)
    lo, hi = record("nonrect",(s,1),mu,k,f)
    print("NONRECT", m, k, "bounds", (lo,hi), "row[110], positive term[110], hook[110]",
          (r0[110],z[110],f[110]), flush=True)
print("NONRECT TOTAL", dict(stats["nonrect"]), "seconds", round(monotonic()-start,1))
```
