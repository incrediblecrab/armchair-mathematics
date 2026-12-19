```python
from functools import lru_cache
import shutil, importlib.util, tempfile, os

# Size the exact interlacing calculation for the central weight before
# choosing whether to materialize its transitions or sum them implicitly.
n = 12
lam = tuple(range(22, -1, -2))

def bounds(r, i):
    return lam[i+n-r], lam[i]

def layer_size(r):
    @lru_cache(None)
    def f(i, prev, left):
        if i == r:
            return int(left == 0)
        lo, hi = bounds(r, i)
        return sum(f(i+1, x, left-x) for x in range(lo, min(hi,prev,left)+1))
    return f(0,22,11*r)

def edge_count(r):
    @lru_cache(None)
    def f(i, prev, a, b):
        if i == r:
            return int(a == b == 0)
        lo, hi = bounds(r,i)
        ans = 0
        for x in range(lo, min(hi,prev,a)+1):
            if i == r-1:
                ans += (x == a and b == 0)
            else:
                lo2,hi2 = bounds(r-1,i)
                for y in range(lo2,min(x,hi2,b)+1):
                    ans += f(i+1,y,a-x,b-y)
        return ans
    return f(0,22,11*r,11*(r-1))

print("compiler", shutil.which("g++"), "numba", bool(importlib.util.find_spec("numba")))
print("r, central shapes, central horizontal-strip edges")
for r in range(1,13):
    print(r, layer_size(r), edge_count(r), flush=True)
```

