```python
from math import comb
from operator import add, sub
from itertools import islice
from time import monotonic

def multiply_factor(c, d):
    for hi in range(len(c), d, -2048):
        lo = max(d, hi - 2048)
        c[lo:hi] = map(sub, c[lo:hi], c[lo-d:hi-d])

def divide_factor(c, d):
    # Within one block every source coefficient has already been updated.
    for lo in range(d, len(c), d):
        hi = min(lo + d, len(c))
        c[lo:hi] = map(add, c[lo:hi], c[lo-d:hi-d])

start = monotonic()
tested = 0
zero_pairs = []
minima = []
for n in range(1, 101):
    m = 5*n
    T = (5*m*(m-1) + 4)//2
    if n == 1:
        c = [1, -1] + [0]*(T-1)
        numer = range(26, 31)
        denom = [2, 3, 4, 5, 9, 14]
    else:
        u = m-5
        old_T = len(c)-1
        end = min(T, 2*old_T)
        c.extend(reversed(c[2*old_T-end:old_T]))
        c.extend([0]*(T-end))
        numer = [2*u-1, 3*u-1, *range(6*u+1, 6*m+1)]
        denom = [2*m-1, 3*m-1, *range(u+1, m+1), *range(5*u+1, 5*m+1)]
    for d in numer:
        multiply_factor(c, d)
    for d in denom:
        divide_factor(c, d)

    assert len(c) == T+1 and c[:2] == [1, -1]
    assert (2*sum(c)-c[T])*(2*m-1)*(3*m-1) == comb(6*m, m), n
    low = min(islice(c, m+1, None))
    if low < 0:
        k = next(k for k in range(m+1, T+1) if c[k] < 0)
        print("FIRST NEGATIVE (n,k,coefficient):", (n, k, c[k]), flush=True)
        break

    tested += T-m
    minima.append(low)
    if low == 0:
        zero_pairs.extend((n, k) for k in range(m+1, T+1) if c[k] == 0)
    if n <= 3 or n % 10 == 0:
        print("n,T,first minimizer,minimum,cumulative tests:",
              n, T, c.index(low, m+1), low, tested, flush=True)
else:
    assert tested == sum((125*n*n-25*n+4)//2-5*n for n in range(1, 101))
    print("COMPLETE: tested, positive, negative:", tested, tested-len(zero_pairs), 0)
    print("All zero pairs:", zero_pairs)
    print("Steps where row minimum did not strictly increase:",
          [(i+2, x, y) for i, (x, y) in enumerate(zip(minima, minima[1:])) if y <= x])
    print("Seconds:", round(monotonic()-start, 2))
```
