```python
from decimal import Decimal, getcontext
from math import comb, factorial, isqrt

getcontext().prec = 70
D = Decimal
scale = 10**12
r = (3 + D(5).sqrt()) / 2
transition = (3 + 2 * D(2).sqrt()) / r.ln()
r_bin = (3 * scale + isqrt(5 * scale**2)) // 2

def mass(n, k):
    assert 1 <= k <= n and n < 2*k + 2
    u = n - k
    term = comb(n, u)**2 * factorial(u)
    total = term
    for i in range(u):
        num = (2*k + 2*i) * (2*k + 2*i + 1) * (u-i)
        den = (i+1) * (2*k+i) * (k+i+1)**2
        term, rem = divmod(term * num, den)
        assert rem == 0
        total += -term if i % 2 == 0 else term
    return total

assert [mass(10, k) for k in range(5, 11)] == [1100902, 296326, 38281, 2521, 81, 1]

def ratio(left, center, right):
    x, y = center * center, left * right
    assert y > 0
    q = (scale * x) // y
    above = q > r_bin if q != r_bin else x >= 2*y and x*x - 3*x*y + y*y >= 0
    return q, above

def test(j, n):
    t = isqrt(2*n*n)
    k = 2*n - t - int((2*t+1)**2 < 8*n*n)
    lo = k-j-2
    a = [mass(n, h) for h in range(lo, k+j+3)]
    first_r = None
    for depth in range(j+3):
        for h, v in enumerate(a, lo):
            if v <= 0:
                print("NONPOSITIVE", n, h, depth, "sign", (v > 0)-(v < 0),
                      "bits", v.bit_length(), "mod1000000007", v % 1000000007, flush=True)
                return
        m = k-lo
        if len(a) >= 3:
            q, above = ratio(*a[m-1:m+2])
            if above and first_r is None:
                first_r = depth
            if depth == j:
                bins = [ratio(*a[i:i+3])[0] for i in range(3)]
                at_j = (bins, above)
            if depth == j+1:
                next_bin = q
        if depth < j+2:
            a = [b*b-l*h for l, b, h in zip(a, a[1:], a[2:])]
            lo += 1
    print(j, n, k, at_j[0], at_j[1], next_bin, first_r, "all positive", flush=True)

print("bins are floor(10^12 R); r bin =", r_bin)
print("j n k | depth-j bins at k-1,k,k+1 | center >= r | depth-(j+1) center bin | first center depth >= r")
for j in (6, 7, 8):
    base = int((1 << j) * transition)
    for e in (-1, 0, 1, 2):
        test(j, base + e)
```
