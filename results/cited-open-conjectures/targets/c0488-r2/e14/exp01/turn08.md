```python
from itertools import product
from math import comb

def ci(ds):
    c = [1]
    for d in ds:
        c = [sum(c[max(0, k-d+1):k+1]) for k in range(len(c)+d-1)]
    return tuple(c)

def mac(v, i):
    ans = 0
    for j in range(i, 0, -1):
        if not v:
            break
        n = j
        while comb(n+1, j) <= v:
            n += 1
        v -= comb(n, j)
        ans += comb(n+1, j+1)
    return ans

def linked(h, ds):
    p = ci(ds)
    if any(h[len(p):]):
        return False
    h = (h + (0,)*len(p))[:len(p)]
    if not all(0 <= v <= cap for v, cap in zip(h, p)):
        return False
    residual = tuple(cap-v for cap, v in zip(p, h))[::-1]
    for a in (h, residual):
        if a[0] == 0 and any(a):
            return False
        for k in range(1, len(a)-1):
            if a[k+1] > mac(a[k], k) - int(k >= 3 and a[k] > 0):
                return False
    return True

for end in (1, 2):
    h = (1, 3, 6, 10, 7, 7, 5, end, 0)
    # No ternary equation below degree four, so the trace of a nonzero
    # linear factor starts (1,2,3,4). A binary (4,4) link caps its tail.
    forward = []
    for tail in product(range(4), range(3), range(2)):
        x = (1, 2, 3, 4) + tail + (0, 0)
        y = tuple(v-u for v, u in zip(h[1:], x[1:])) + (0,)
        if linked(x, (4,4)) and linked(y, (3,4,4)):
            forward.append((x, y))
    assert len(forward) == 1
    x, y = forward[0]
    # If LG is the forced quartic, write w=h(A/ann(G)), z=h(A/(G)).
    # G is not in the ideal, hence w[0]=1. z[4]=h[4]-w[1] >= y[4].
    assert h[4] - y[4] == 0
    w = (1,) + (0,)*8
    z = tuple(v-(w[k-3] if k >= 3 else 0) for k, v in enumerate(h))
    dual = tuple(cap-v for cap, v in zip(ci((3,4,4)), z))[::-1]
    assert dual[3] > mac(dual[2], 2)
    print("ternary length", sum(h), "unique (linear trace,linear colon)", (x,y),
          "forced cubic trace", z, "reflected residual", dual,
          "degree-3 residual entry / Macaulay cap", (dual[3], mac(dual[2],2)))
```
