```python
from math import isqrt
from fractions import Fraction
from itertools import product

Q = 1 << 160
axes = sorted(set(range(1, 41)) | {2**k for k in (6, 8, 12, 16, 24, 32, 48, 64)})
cases = set(product(axes, axes[1:], axes))
for t in axes[1:]:
    for s in (1, t-1, t, t+1, t*t):
        for u in (1, t-1, t, t+1, t*t):
            cases.update(((s,t,u), (t,max(2,s),u), (s,max(2,u),t)))

def randic_bounds(a,b,p):
    h, d = 2*a+b+p-1, a+b-1
    # (edge count, product of endpoint degrees), summed over both copies
    types = ((a*(2*a-1), h*h), (b*(b-1), d*d), (2*a*b, h*d), (2*a*p, h*a))
    lo = hi = 0
    for m, z in types:
        v = (Q*m)**2
        k = isqrt(v//z)
        lo += k
        hi += k + (k*k*z != v)
    return lo, hi

def sign_at(k,a,b,p):
    # Sign of k/Q - (lambda_2+1); clear denominators only above b.
    if k <= b*Q:
        return -1
    return k*(k-b*Q)*(k-Q) - Q*Q*a*(b*(k-Q) + p*(k-b*Q))

def gap(a,b,p):
    rl, ru = randic_bounds(a,b,p)
    l, u = b*Q, (2*a+b+p)*Q
    while u-l > 1:
        k = (l+u)//2
        if sign_at(k,a,b,p) < 0:
            l = k
        else:
            u = k
    return Fraction(rl-u,Q), Fraction(ru-l,Q)

positive = negative = unresolved = 0
for a,b,p in sorted(cases):
    lo, hi = randic_bounds(a,b,p)
    if sign_at(lo,a,b,p) > 0:
        positive += 1
    elif sign_at(hi,a,b,p) < 0:
        negative += 1
        if negative == 1:
            print("COUNTEREXAMPLE (a,b,p):", (a,b,p), "R bounds:", Fraction(lo,Q), Fraction(hi,Q))
            print("upper endpoint certificate:", sign_at(hi,a,b,p))
    else:
        unresolved += 1
        if unresolved == 1:
            print("First unresolved:", (a,b,p))
print("Strictly positive, strictly negative, unresolved:", positive, negative, unresolved)
for a,b,p in ((1,16,1),(1,256,1),(1,65536,1),(1,256,16),(1,256,256),
              (16,256,1),(256,256,1),(256,2,1),(256,2,256),(1,2,65536)):
    lo,hi = gap(a,b,p)
    print((a,b,p), "gap in", (lo*10**9).__floor__(), "to", (hi*10**9).__ceil__(), "units of 1e-9")
```
