```python
from math import comb, factorial
import sys

sys.set_int_max_str_digits(0)

def partitions(left, cap, parts):
    if left == 0:
        yield parts
        return
    for width in range(min(left, cap), 0, -1):
        parts.append(width)
        yield from partitions(left - width, width, parts)
        parts.pop()

def rsk_row(n):
    fact = factorial(n)
    a = [0] * (n + 2)  # exterior zeros at 0 and n+1
    count = 0
    for shape in partitions(n, n, []):
        below = [0] * shape[0]
        hooks = 1
        for width in reversed(shape):
            for j in range(width):
                hooks *= width - j + below[j]
                below[j] += 1
        f, rem = divmod(fact, hooks)
        assert rem == 0
        a[shape[0]] += f * f
        count += 1
    assert sum(a) == fact and a[1] == a[n] == 1
    assert a[2] == comb(2*n, n) // (n+1) - 1
    assert a[n-1] == (n-1)**2
    print(f"n={n} partitions={count} sum=n!", flush=True)
    return a

for n in (51, 55, 60):
    a = rsk_row(n)
    for depth in range(13):
        negatives = [k for k in range(1, n+1) if a[k] < 0]
        if negatives:
            k = negatives[0]
            u, v, w = prev[k-1:k+2]
            assert v*v - u*w == a[k] < 0
            print(f"FAIL n={n} depth={depth} k={k}")
            print(f"u={u}\nv={v}\nw={w}\nv^2-uw={a[k]}", flush=True)
            break

        squares = [x*x for x in a[1:-1]]
        products = [u*w for u, w in zip(a[:-2], a[2:])]
        bad = sum(s < 3*p for s, p in zip(squares, products))
        # Exact lower bound on the minimum ratio, rounded down to millionths.
        floor_ratio, k = min((10**6*s // p, k)
                             for k, (s, p) in enumerate(zip(squares, products), 1)
                             if p > 0)
        print(f"depth={depth} factor3_violations={bad} "
              f"floor(10^6*min_ratio)={floor_ratio} attained_floor_at_k={k}",
              flush=True)
        if bad == 0:
            print(f"CERTIFIED n={n} first_factor3_depth={depth}", flush=True)
            break
        if depth == 12:
            print(f"SURVIVED n={n} through depth 12 only", flush=True)
            break
        prev, a = a, [0] + [s-p for s, p in zip(squares, products)] + [0]
```
