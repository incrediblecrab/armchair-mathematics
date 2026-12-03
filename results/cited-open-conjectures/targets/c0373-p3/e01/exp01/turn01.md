```python
from math import factorial
import sys

sys.set_int_max_str_digits(0)
N = 60
fac = [factorial(i) for i in range(N + 1)]

def lis_row(n):
    a = [0] * (n + 2)
    shifted = []  # Tail row lengths, bottom to top, plus their zero-based indices.

    def add_row_hooks(r):
        # For a tail of height d, the new top row's hooks are 1,...,r+d
        # with the d values r+d-shifted[i] removed.
        s = r + len(shifted)
        omitted = 1
        for c in shifted:
            omitted *= s - c
        return fac[s] // omitted

    def visit(remaining, smallest_next, tail_hooks):
        d = len(shifted)
        k, h = remaining, d + 1
        dim, rem = divmod(fac[n], tail_hooks * add_row_hooks(k))
        assert rem == 0
        weight = dim * dim
        a[k] += weight
        if k > h:
            a[h] += weight  # Transpose: same hooks, first row h.

        # Build bottom to top, visiting exactly the shapes of width >= height.
        for r in range(smallest_next, min(remaining // 2, remaining - d - 2) + 1):
            hooks = tail_hooks * add_row_hooks(r)
            shifted.append(r + d)
            visit(remaining - r, r, hooks)
            shifted.pop()

    visit(n, 1, 1)
    assert a[1] == a[n] == 1 and sum(a) == fac[n]
    return a

def invariant(a):
    for k in range(1, len(a) - 1):
        x, y = a[k] ** 2, a[k - 1] * a[k + 1]
        if x < 2 * y or x*x - 3*x*y + y*y < 0:
            return False
    return True

def search():
    depths = {}
    for n in range(1, N + 1):
        original = a = lis_row(n)
        j = 0
        while not invariant(a):
            b = [0] + [a[k]**2 - a[k-1]*a[k+1] for k in range(1, n+1)] + [0]
            j += 1
            for k in range(1, n+1):
                if b[k] < 0:
                    print("FAIL n,k,j:", n, k, j)
                    print("Initial coefficients at indices", max(1,k-j), "through", min(n,k+j),
                          ":", original[max(1,k-j):min(n,k+j)+1])
                    for i in (k-1, k, k+1):
                        print(f"L^{j-1}[{i}] =", a[i])
                    print(f"L^{j}[{k}] =", b[k])
                    print("Earlier certified rows grouped by depth:", depths)
                    return
            a = b
        depths.setdefault(j, []).append(n)
        if n % 10 == 0:
            print("Certified through", n, flush=True)
    print("All rows certified. Rows grouped by first invariant depth:", depths)

search()
```
