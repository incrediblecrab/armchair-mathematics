```python
from math import comb, factorial, isqrt
from decimal import Decimal, getcontext, localcontext, Inexact, ROUND_FLOOR, ROUND_CEILING, MAX_EMAX, MIN_EMIN

p = 11
n = 1 << p
D = p - 2
f = 2*n - isqrt(2*n*n) - 1  # floor((2-sqrt(2))*n)
left, right = f-3, f+4
pred = (4*n + 3 - isqrt(2*(2*n-1)**2) - 1)//2

def count(k):
    assert n < 2*k+2
    t = comb(n, k)**2 * factorial(n-k)
    total = t
    for h in range(n-k):
        num = (n-k-h)*(2*k+2*h)*(2*k+2*h+1)
        den = (k+h+1)**2*(h+1)*(2*k+h)
        t, rem = divmod(t*num, den)
        assert rem == 0
        total += -t if h % 2 == 0 else t
    assert total > 0
    return Decimal(total)

start = left-D-1
row = [count(k) for k in range(start, right+D+2)]
ctx = getcontext()
ctx.Emax, ctx.Emin = MAX_EMAX, MIN_EMIN
ctx.prec = (max(a.adjusted() for a in row)+2) * (1 << D) + 10
ctx.traps[Inexact] = True  # Every L subtraction and product must be exact.

def qfloor(a,b,c):
    with localcontext() as w:
        w.prec = 50
        w.traps[Inexact] = False
        w.rounding = ROUND_FLOOR
        al, bl, cl = +a, +b, +c
        w.rounding = ROUND_CEILING
        ah, bh, ch = +a, +b, +c
        upper = (ah/bl)*(ch/bl)*Decimal(10**15)
        w.rounding = ROUND_FLOOR
        lower = (al/bh)*(cl/bh)*Decimal(10**15)
    assert int(lower) == int(upper)
    return int(lower)

print("n, target sites, predicted bracket:", n, (left,right), (pred,pred+1), flush=True)
print("depth  min_floor(10^15 q)  max_floor(10^15 q)  maximizer(s)", flush=True)
for d in range(D+1):
    assert all(a > 0 for a in row)
    qs = {k:qfloor(*row[k-start-1:k-start+2]) for k in range(left,right+1)}
    print(d, min(qs.values()), max(qs.values()),
          [k for k in qs if qs[k] == max(qs.values())], flush=True)
    if d < D:
        row = [b*b-a*c for a,b,c in zip(row,row[1:],row[2:])]
        start += 1
```
