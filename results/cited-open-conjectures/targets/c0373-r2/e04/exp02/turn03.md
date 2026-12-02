```python
from fractions import Fraction
from math import comb, factorial, prod
from operator import sub
from time import monotonic

N, T, scale = 1281, 6, 10**12
targets = range(21, 25)
start = monotonic()

def partitions(n, cap):
    if n == 0:
        yield ()
    for v in range(min(n, cap), 0, -1):
        for rest in partitions(n-v, v):
            yield (v,) + rest

def diff(y):
    return list(map(sub, y[1:], y))

def base_column(e, size):
    ns = range(2*e, 4*e+2)
    fac = [factorial(i) for i in range(ns.stop)]
    falling = [[fac[n] // fac[n-e+r] for n in ns] for r in range(e+1)]
    y = [0]*len(ns)
    for mu in partitions(e, e):
        r = len(mu)
        b = [v+r-i for i, v in enumerate(mu, 1)]
        den, rem = divmod(prod(fac[v] for v in b),
                          prod(v-w for i, v in enumerate(b) for w in b[i+1:]))
        assert rem == 0
        offsets = [e+v-i for i, v in enumerate(mu, 1)]
        for s, n in enumerate(ns):
            f, rem = divmod(falling[r][s]*prod(n-t for t in offsets), den)
            assert rem == 0
            y[s] += f*f
    c = []
    for _ in range(2*e+1):
        c.append(y[0])
        y = diff(y)
    assert y == [0] and c[-1] == fac[2*e] // fac[e]

    choose = [comb(N-2*e, i) for i in range(len(c))]
    u = [sum(c[t]*choose[t-i] for t in range(i, len(c))) for i in range(len(c))]
    out = []
    for _ in range(size):
        out.append(u[0])
        for i in range(len(c)-1):
            u[i] += u[i+1]

    for index in (0, size-1):
        n = N+index
        k = n-e
        assert out[index] == sum((-1)**h * comb(2*k+2*h-1, h)
                                 * comb(n, e-h)**2 * fac[e-h] for h in range(e+1))
    return out

def certificate(values, degree):
    y = values[:degree+2]
    count, first_bad = 0, None
    for i in range(degree+1):
        if y[0] > 0:
            count += 1
        elif first_bad is None:
            first_bad = (i, int(y[0] < 0))
        y = diff(y)
    assert y == [0]
    return count, first_bad

size = (4*max(targets) << T)+2
base = {e: base_column(e, size)
        for e in range(min(targets)-T-1, max(targets)+T+2)}
print("d T positive_F_differences positive_H_differences exceptions "
      "floor(1e12*q_at_1281)[T-1,T] floor(1e12*q_T_at_infinity) seconds", flush=True)

for d in targets:
    D = 4*d << T
    a = {e: base[e][:D+2] for e in range(d-T-1, d+T+2)}
    lead = {e: Fraction(1, factorial(e)) for e in a}
    fcount, exceptions, qend = 0, [], []
    for j in range(T+1):
        count, bad = certificate(a[d], 2*d << j)
        fcount += count
        if bad is not None:
            exceptions.append(("F", j, bad, "first_negative_sample",
                               next((N+i for i,v in enumerate(a[d]) if v < 0), None)))
        if j >= T-1:
            qend.append(scale*a[d-1][0]*a[d+1][0] // a[d][0]**2)
        if j < T:
            inner = range(min(a)+1, max(a))
            a = {e: [v*v-u*w for u,v,w in zip(a[e-1], a[e], a[e+1])]
                 for e in inner}
            lead = {e: lead[e]**2-lead[e-1]*lead[e+1] for e in inner}
    H = [3*v*v-8*u*w for u,v,w in zip(a[d-1], a[d], a[d+1])]
    hcount, bad = certificate(H, D)
    if bad is not None:
        exceptions.append(("H", T, bad, "first_negative_sample",
                           next((N+i for i,v in enumerate(H) if v < 0), None)))
    qinf = lead[d-1]*lead[d+1]/lead[d]**2
    print(d, T, fcount, hcount, exceptions, qend, scale*qinf.numerator//qinf.denominator,
          round(monotonic()-start, 2), flush=True)
```
