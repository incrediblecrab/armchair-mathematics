```python
from functools import lru_cache
from shutil import which
import platform

n, w = 12, 11
print("compiler", which("g++"), which("clang++"), platform.machine())

def count(bounds, totals):
    @lru_cache(None)
    def visit(i, hi, a, b):
        if min(a, b) < 0:
            return 0
        if i == len(bounds):
            return int(a == b == 0)
        lo, up, row = bounds[i]
        return sum(visit(i + 1, x, a - (row == 0)*x, b - (row == 1)*x)
                   for x in range(lo, min(up, hi) + 1))
    return visit(0, 22, *totals)

for d in range(1, n+1):
    top = [(2*(d-i), 2*(n-i), 0) for i in range(1, d+1)]
    bot = [(2*(d-1-i), 2*(n-i), 1) for i in range(1, d)]
    pairs = [v for i in range(d) for v in ([top[i], bot[i]] if i < d-1 else [top[i]])]
    print(d, "states", count(top, (w*d, 0)),
          "interlacing pairs", count(pairs, (w*d, w*(d-1))), flush=True)
```
