```python
from fractions import Fraction
import sympy as sp

def orbit_tree(b, q, h, delete_long):
    parent, copies, size, depth = [-1], [1], [1], [0]

    def add(p, k):
        parent.append(p)
        copies.append(k)
        size.append(k * size[p])
        depth.append(depth[p] + 1)
        return len(parent) - 1

    def full(p, k, height):
        if k and height:
            p = add(p, k)
            for _ in range(height - 1):
                p = add(p, b)

    full(0, q - int(delete_long), h + 1)
    full(0, b + 1 - q - int(not delete_long), h)
    H = h + int(delete_long)
    p = 0
    for d in range(1, H):
        p = add(p, 1)
        full(p, b - 1, H - d)

    n = sum(size)
    assert n == (b + 1) * (b**h - 1) // (b - 1) + q * b**h
    def times_D(x):
        sub = x.copy()
        for i in range(len(x) - 1, 0, -1):
            sub[parent[i]] += copies[i] * sub[i]
        total = sub[0]
        y = [sum(a * d * v for a, d, v in zip(size, depth, x))]
        for i in range(1, len(x)):
            y.append(y[parent[i]] + total - 2 * sub[i])
        return y
    return n, len(size), times_D

scale = 10**9
def enclose(b, q, h, delete_long):
    n, k, D = orbit_tree(b, q, h, delete_long)
    M = (n * (h + 1) + 1) << 72
    x = [M] * k
    for m in range(180):
        y = D(x)
        lo = min(a * scale // c for a, c in zip(y, x))
        hi = max(-(-a * scale // c) for a, c in zip(y, x))
        if hi - lo <= 2:
            return lo, hi, m
        x = [a * M // y[0] for a in y]
    raise ArithmeticError((b, q, h, delete_long, hi - lo))

def compare(b, q, h):
    lc, uc, mc = enclose(b, q, h, True)
    lt, ut, mt = enclose(b, q, h, False)
    return lt - uc, ut - lc, (lc, uc), (lt, ut), max(mc, mt)

grid = {(b, q, h) for b in range(2, 13) for q in range(2, b + 1)
        for h in range(1, 9)}
grid |= {(2, 2, h) for h in (12, 16, 24, 32, 48, 64, 96)}
grid |= {(b, q, h) for b in (32, 128, 1024) for q in (2, b // 2, b)
         for h in (1, 2, 4, 8)}
results = {key: compare(*key) for key in sorted(grid)}
print("scale", scale, "cases", len(results),
      "strict losses", sum(v[0] > 0 for v in results.values()),
      "max iterations", max(v[-1] for v in results.values()))
best = min(results, key=lambda k: results[k][0])
print("smallest lower endpoint", best, results[best])
for h in (1, 2, 4, 8, 16, 32, 64, 96):
    print("cubic h", h, "gap numerators", results[2, 2, h][:2])
print("cubic h=2 radius numerators C,T", results[2, 2, 2][2:4])

# Independent exact calculation on the six-vertex half of the symmetric
# core for b=q=h=2.  "" is the root, "00" the missing marked leaf.
I = ["", "0", "1", "01", "10", "11"]
def kernel(a, b):
    d = 0
    for x, y in zip(a, b):
        if x != y:
            break
        d += 1
    return 1 + 2*d

K = sp.Matrix([[kernel(a, b) for b in I] for a in I])
t = I.index("0")
p = I.index("10")
z = sp.symbols("z")
A = sp.eye(len(I)) + z*K.inv()
effective_gain = sp.factor(z * A.cofactor(t, p) / A.det())
print("exact effective coupling gain for one extra leaf:", effective_gain)
```
