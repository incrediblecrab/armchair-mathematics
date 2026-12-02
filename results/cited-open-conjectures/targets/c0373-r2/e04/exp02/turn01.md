```python
from math import comb, factorial, prod
from fractions import Fraction
from time import monotonic

N = 1281
targets = [(9, 4)] + [(d, (d - 1).bit_length() + 1) for d in range(10, 17)]
scale = 10**12
start = monotonic()

def partitions(n, cap):
    if n == 0:
        yield ()
    for v in range(min(n, cap), 0, -1):
        for rest in partitions(n - v, v):
            yield (v,) + rest

def diff(y):
    return [b - a for a, b in zip(y, y[1:])]

def base_column(e, size):
    ns = range(2*e, 4*e + 2)
    y = [0] * len(ns)
    # RSK: sum the squared dimensions of (n-e, mu), mu a partition of e.
    for mu in partitions(e, e):
        r = len(mu)
        b = [v + r - i for i, v in enumerate(mu, 1)]
        hooks = prod(factorial(t) for t in b) // prod(
            v - w for i, v in enumerate(b) for w in b[i+1:])
        offsets = [e + v - i for i, v in enumerate(mu, 1)]
        for s, n in enumerate(ns):
            num = (factorial(n) // factorial(n-e+r)) * prod(n-t for t in offsets)
            f, rem = divmod(num, hooks)
            assert rem == 0
            y[s] += f*f
    # The dimension formula above is polynomial of degree e in n.
    c = []
    for _ in range(2*e + 1):
        c.append(y[0])
        y = diff(y)
    assert y == [0] and c[-1] == factorial(2*e) // factorial(e)
    choose = [comb(N-2*e, i) for i in range(len(c))]
    u = [sum(c[t] * choose[t-i] for t in range(i, len(c))) for i in range(len(c))]
    out = []
    for _ in range(size):
        out.append(u[0])
        for i in range(len(c)-1):
            u[i] += u[i+1]
    return out

def certificate(values, degree):
    # Newton expansion at N; check every coefficient plus one vanishing difference.
    y = values[:degree+2]
    first_nonpositive = None
    for order in range(degree+1):
        if y[0] <= 0 and first_nonpositive is None:
            first_nonpositive = (order, (y[0] > 0) - (y[0] < 0))
        y = diff(y)
    assert y == [0]
    return first_nonpositive

maxsize = max((4*d << T) + 2 for d, T in targets)
needed = sorted({e for d, T in targets for e in range(d-T-1, d+T+2)})
base = {e: base_column(e, maxsize) for e in needed}

print("d T positive_F_differences positive_H_differences exceptions "
      "floor(1e12*q_at_1281)[T-1,T] floor(1e12*q_T_at_infinity) seconds", flush=True)
for d, T in targets:
    D = 4*d << T
    a = {e: base[e][:D+2] for e in range(d-T-1, d+T+2)}
    lead = {e: Fraction(1, factorial(e)) for e in a}
    exceptions = []
    Fcount = 0
    qend = []
    for j in range(T+1):
        degree = 2*d << j
        bad = certificate(a[d], degree)
        if bad is None:
            Fcount += degree+1
        else:
            exceptions.append(("F", j, bad))
            neg = next((N+i for i, v in enumerate(a[d]) if v < 0), None)
            if neg is not None:
                print("NEGATIVE ITERATE: n, defect, depth =", neg, d, j, flush=True)
        if j >= T-1:
            qend.append(scale*a[d-1][0]*a[d+1][0] // a[d][0]**2)
        if j < T:
            inner = range(min(a)+1, max(a))
            a = {e: [v*v - u*w for u, v, w in zip(a[e-1], a[e], a[e+1])]
                 for e in inner}
            lead = {e: lead[e]**2 - lead[e-1]*lead[e+1] for e in inner}
    H = [3*v*v - 8*u*w for u, v, w in zip(a[d-1], a[d], a[d+1])]
    bad = certificate(H, D)
    if bad is not None:
        exceptions.append(("H", T, bad, "first_negative_sample",
                           next((N+i for i, v in enumerate(H) if v < 0), None)))
    qinf = lead[d-1]*lead[d+1]/lead[d]**2
    print(d, T, Fcount, D+1 if bad is None else 0, exceptions, qend,
          scale*qinf.numerator//qinf.denominator, round(monotonic()-start, 2), flush=True)
```
