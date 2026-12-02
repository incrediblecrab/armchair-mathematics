```python
from itertools import accumulate
from math import factorial
from time import monotonic

# A dyadic sign certificate avoids large Sturm remainders at higher ranks.
# For |x| <= 1, rounding once per Horner step gives total error <= degree.
def sign_at(a, p, q):  # x = -p/2**q
    h = a[-1]
    for c in reversed(a[:-1]):
        h = c - ((p * h) >> q)
    if abs(h) <= len(a) - 1:
        h = a[-1]
        for j, c in enumerate(reversed(a[:-1]), 1):
            h = (c << (q*j)) - p*h
    return (h > 0) - (h < 0)

def certify(f):
    d = len(f)-1
    if d % 2:
        a = [f[0]]
        for c in f[1:-1]:
            a.append(c-a[-1])
        assert a[-1] == f[-1]  # f = (1+x)*a
    else:
        a = f
    assert a == a[::-1]
    m = d//2
    for density in (2, 4, 8, 16):
        witnesses = []
        def visit(p, q):
            s = sign_at(a, p, q)
            if s and (not witnesses or witnesses[-1][2] != s):
                witnesses.append((p, q, s))
        for j in range(d+2):
            v = (j+1)**2
            target = (density*d + v-1)//v
            e = (target-1).bit_length()
            steps = 1 << e
            for p in range(2*steps, steps, -1):
                visit(p, j+1+e)
        visit(0, 0)
        if len(witnesses) == m+1:
            # m roots in (-1,0), m distinct reciprocals, plus -1 for odd d.
            # The full degree is exhausted, forcing Sturm variations (d,0).
            return witnesses
    return None

start = monotonic()
F = [None, [1]]
stir = [0, 1]
last = 72
for n in range(2, 321):
    old = stir + [0]
    stir = [0] + [k*old[k]+old[k-1] for k in range(1, n+1)]
    diff = [0]*(n+1)
    for k in range(1, n):
        d = n-k
        w = stir[k] if d % 2 else -stir[k]
        for i, c in enumerate(F[k]):
            t = w*c
            diff[i] += t
            diff[i+d+1] -= t
    f = list(accumulate(diff[:n]))
    assert f.pop() == -((-1)**(n-1))
    assert f == f[::-1] and f[0] == factorial(n-1)
    F.append(f)
    if n != 9 and n <= 72:
        continue
    cert = certify(f)
    if cert is None:
        print("Dyadic grid inconclusive; needs exact follow-up at N =", n, flush=True)
        break
    if n == 9:
        print("N=9 alternating witnesses for F_9/(1+x): (p,q,sign) at -p/2^q",
              cert, flush=True)
    else:
        last = n
        if n == 73 or n % 25 == 0:
            print("N, deg L, V(-inf), V(0):", (n, n-2, n-2, 0),
                  "elapsed", round(monotonic()-start, 1), flush=True)
    if monotonic()-start > 235:
        break
print("Contiguous certified extension: 73 through", last)
```
