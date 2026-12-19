```python
from bisect import bisect_right
from collections import Counter
from fractions import Fraction
from itertools import groupby
from math import comb, factorial, prod
from time import monotonic

start = monotonic()
W = 60
byte = [bytes([i]) for i in range(128)]
df = [1]
for d in range(1, 128):
    df.append(df[-1] * (2*d + 1))  # (2d+1)!!

# M is the disconnected moment multiplied by 8^L * product (2d_i+1)!!,
# where L=(2*sum(d_i)+n)/3 is additive over components. Both DVV
# operations reduce L by one. In the disconnected moment the two node
# marks can lie on the same or different components, so one linear term
# accounts for both the genus-drop and separating terms of (1-22).
memo = {b"": 1}
for g in range(1, 22):
    d = 3*g - 2
    v, r = divmod(8**(2*g-1) * df[d], 24**g * factorial(g))
    assert r == 0
    memo[byte[d]] = v

def moment(ds):
    hit = memo.get(ds)
    if hit is not None:
        return hit
    d, R = ds[0], ds[1:]
    if d == 1:
        # The +1 is the exceptional singleton <tau_1>_1.
        ans = (8*(2*sum(R) + len(R)) + 1) * moment(R)
    else:
        ans = 0
        i = 0
        while i < len(R):
            t = R[i]
            j = bisect_right(R, t, i+1)
            if d == 0:
                if t:
                    child = R[:i] + byte[t-1] + R[i+1:]
                    ans += (j-i)*(2*t+1)*moment(child)
            else:
                u = d+t-1
                k = bisect_right(R, u, j)
                child = R[:i] + R[i+1:k] + byte[u] + R[k:]
                ans += (j-i)*(2*t+1)*moment(child)
            i = j
        ans *= 8
        if d == 0:
            z = R.count(0)
            if z >= 2:
                ans += 8*comb(z, 2)*moment(R[2:])
        else:
            for a in range((d-2)//2+1):
                b = d-2-a
                ans += (4 if a == b else 8)*moment(byte[a]+byte[b]+R)
    memo[ds] = ans
    return ans

def tuples(s, lo=2, pre=b""):
    if s >= lo:
        yield pre + byte[s+1]
    for w in range(lo, s//2+1):
        yield from tuples(s-w, w, pre+byte[w+1])

# Distinct multiplicity vectors have distinct additive keys through weight 60.
# Substitute x_w -> B_w*x_w in the exponential moment series, where B_w
# contains each prime <= floor(60/w). Then B_w^m/m! is an exact integer.
primes = [p for p in range(2, 31) if all(p % j for j in range(2, int(p**0.5)+1))]
stride, factor, radix = {}, {}, 1
for w in range(2, W+1):
    stride[w] = radix
    top = W//w
    radix *= top+1
    B = prod(p for p in primes if p <= top)
    factor[w] = [B**m // factorial(m) for m in range(top+1)]
    assert all(factor[w][m]*factorial(m) == B**m for m in range(top+1))

def keyscale(ds):
    k, scale = 0, 1
    for d, group in groupby(ds):
        m = sum(1 for _ in group)
        k += m * stride[d-1]
        scale *= factor[d-1][m]
    return k, scale

def vp7(x):
    assert x > 0
    v = 0
    while x % 7 == 0:
        x //= 7
        v += 1
    return v

A, H = {}, {}
for s in range(3, W+1, 3):
    A[s], H[s] = row, der = {}, {}
    for ds in tuples(s):
        k, scale = keyscale(ds)
        val = moment(ds)*scale
        row[k] = val
        der[k] = len(ds)*val
    # If F=log(A), and E counts marks, then (EF)*A=EA.
    # Hence H=EF recovers connected, labelled correlators exactly.
    for u in range(3, s, 3):
        right = A[s-u].items()
        for a, x in H[u].items():
            for b, y in right:
                der[a+b] -= x*y
    if s in (30, 45, 54, 57, 60):
        print("weight", s, "tuples", len(row), "DVV states", len(memo),
              "seconds", round(monotonic()-start, 1), flush=True)

def integral(ds):
    s = sum(ds)-len(ds)
    g = 1+s//3
    k, scale = keyscale(ds)
    num, rem = divmod(H[s][k], len(ds)*scale)
    assert rem == 0 and num > 0
    return Fraction(num, 8**(2*g-2+len(ds))*prod(df[d] for d in ds))

assert integral(bytes([3]*3+[10]*3)) == Fraction(
    9528557906914107067681, 6269502824868986486784000)
assert len(H[60]) == 134647
witness = bytes([3]*5+[5,24,24])
I = integral(witness)
print("existing witness", tuple(witness), I, "denominator exponent", vp7(I.denominator))

hist = Counter()
for ds in tuples(60):
    I = integral(ds)
    e = vp7(I.denominator)
    hist[e] += 1
    if e > 7:
        print("EXCESS", tuple(ds), I, "denominator exponent", e, flush=True)
        break
else:
    print("EXHAUSTED", sum(hist.values()), "denominator-exponent histogram",
          sorted(hist.items()), "seconds", round(monotonic()-start, 1))
```
