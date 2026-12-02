```python
from functools import lru_cache
from math import comb, gcd
from collections import Counter

D = 20

def partitions(n, lo=1):
    if not n:
        yield ()
    for a in range(lo, n + 1):
        for p in partitions(n - a, a):
            yield (a,) + p

# Cost is the number of internal vertices. Repeated length-one paths
# impose the very same inequality, so retain at most one per direction.
sides = []
for n in range(D):
    row = []
    for p in partitions(n):
        q = tuple(a + 1 for a in p)
        for f in ((q,) if not q else (q, (1,) + q)):
            if not f:
                f = (1,)
            row.append((f, gcd(*(a - f[0] for a in f))))
    sides.append(row)

@lru_cache(None)
def divisors(n):
    return tuple(i for i in range(1, n + 1) if n % i == 0)

@lru_cache(8192)
def side_values(f, R, W, k):
    v = [1] * (k * W + 1)
    for a, mult in Counter(f).items():
        if a == 1:
            continue
        b = k * ((a - f[0]) // R) + a - 1
        for u in range(len(v)):
            v[u] *= comb(b + u, a - 1) ** mult
    return tuple(v)

def counts(f, b, R, K):
    W = (f[0] + b[0]) // R
    return [sum(x*y for x, y in zip(side_values(f, R, W, k),
                                     reversed(side_values(b, R, W, k))))
            for k in range(K + 1)]

@lru_cache(None)
def gamma_rows(d, s):
    rows = []
    for i in range(s // 2 + 1):
        r = [(-1)**(i-j) * comb(d+1, i-j) for j in range(i+1)]
        for a, prev in enumerate(rows):
            c = comb(s - 2*a, i - a)
            for j, v in enumerate(prev):
                r[j] -= c * v
        rows.append(r)
    return rows

def gamma(d, s, L):
    return tuple(sum(x*y for x, y in zip(r, L)) for r in gamma_rows(d, s))

def certificate(f, b, R):
    d = 1 + sum(a-1 for a in f+b)
    s = d + 1 - R
    M = -f[0]
    # Independent height convention: sum directly over z=x_B.
    paths = [(a, e, (a+e*M)//R) for e, side in [(1,f),(-1,b)] for a in side]
    L = []
    for k in range(d+1):
        v = 0
        for z in range(-k*((b[0]-M)//R), k*((f[0]+M)//R)+1):
            p = 1
            for a, e, C in paths:
                p *= comb(k*C-e*z+a-1, a-1)
            v += p
        L.append(v)
    h = [sum((-1)**j * comb(d+1,j) * L[i-j] for j in range(i+1))
         for i in range(d+1)]
    g = gamma(d, s, L)
    assert h[s+1:] == [0]*(d-s) and h[:s+1] == h[:s+1][::-1]
    assert all(h[i] == sum(g[j]*comb(s-2*j,i-j) for j in range(len(g))
                           if 0 <= i-j <= s-2*j) for i in range(s+1))
    return dict(forward=f, back=b, R=R, M=M, d=d, s=s, L=L, h=h[:s+1], gamma=g)

control = certificate((1,4), (2,5), 3)
assert control["gamma"] == (1,153,1584,1773)
print("control", control, flush=True)

tested, zeros, constant = Counter(), Counter(), Counter()
coeffs = 0
zero_example = None
for d in range(1, D+1):
    for n in range((d-1)//2 + 1):
        m = d-1-n
        for f, gf in sides[n]:
            for b, gb in sides[m]:
                if n == m and f > b:
                    continue
                # All admissible R, since M is determined modulo R.
                for R in divisors(gcd(f[0]+b[0], gf, gb)):
                    s = d+1-R
                    L = counts(f, b, R, s//2)
                    g = gamma(d, s, L)
                    tested[R] += 1
                    coeffs += len(g)-1
                    if min(g) < 0:
                        print("NEGATIVE", next(i for i,x in enumerate(g) if x < 0),
                              certificate(f,b,R), flush=True)
                        raise SystemExit
                    if len(g) == 1:
                        constant[R] += 1
                    elif 0 in g:
                        zeros[R] += 1
                        if zero_example is None and s >= 6 and len(f)+len(b) >= 3:
                            zero_example = (f,b,R,g)
print("exhaustive through d =", D, "presentations =", sum(tested.values()),
      "nonconstant-index gamma coefficients tested =", coeffs)
print("by R: (R, tested, no gamma beyond gamma_0, at least one zero)",
      [(r,tested[r],constant[r],zeros[r]) for r in sorted(tested)])
print("zero example", zero_example)
```
