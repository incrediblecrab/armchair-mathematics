```python
from itertools import combinations
from functools import lru_cache

def orbit(x, y):
    x, y = sorted((x, y))
    if y < 6:
        return min(y - x, 6 - y + x)
    if x < 6:
        return 7 if y == 9 else 4 + (y - 6 - x) % 3
    if y < 9:
        return 8 + int(x != y)
    return 11 if x == 9 else 10

bit = [[1 << orbit(x, y) for y in range(10)] for x in range(10)]
control = (1 << 1) | (1 << 4) | (1 << 10)
assert set(sum(bit, [])) == {1 << i for i in range(12)}

@lru_cache(None)
def rows(mask):
    return tuple(sum(1 << y for y in range(10) if bit[x][y] & mask)
                 for x in range(10))

def graph(n, mask):
    internal, cross = rows(control), rows(mask)
    copies = sum(1 << (10*f) for f in range(n))
    return [(internal[x] << (10*f)) | (cross[x] * (copies ^ (1 << (10*f))))
            for f in range(n) for x in range(10)]

def induced_path(A, n, k):
    full = (1 << (10*n)) - 1
    # Frames are named in first-appearance order along the oriented prefix.
    allowed = [(1 << (10*min(n, f+2))) - 1 for f in range(n)]
    def extend(x, free, top, length):
        choices = A[x] & free & allowed[top]
        if choices and length == k-1:
            return (x, (choices & -choices).bit_length()-1)
        remaining = free & ~(A[x] | (1 << x))
        while choices:
            b = choices & -choices
            choices ^= b
            y = b.bit_length()-1
            rest = extend(y, remaining, max(top, y//10), length+1)
            if rest is not None:
                return (x,) + rest
    for x in (0, 6, 9):
        p = extend(x, full ^ (1 << x), 0, 1)
        if p is not None:
            assert len(set(p)) == k and all(
                bool(A[p[i]] >> p[j] & 1) == (j == i+1)
                for i in range(k) for j in range(i+1, k))
            return p

def dominating_triple(A, n):
    full = (1 << (10*n)) - 1
    closed = [v | (1 << i) for i, v in enumerate(A)]
    for x, y, z in combinations(range(10*min(3,n)), 3):
        if closed[x] | closed[y] | closed[z] == full:
            return x, y, z

assert all(a.bit_count() == 3 for a in graph(1, control))
assert induced_path(graph(1, control), 1, 5) is not None
assert induced_path(graph(1, control), 1, 6) is None
surviving = list(range(1, 4096))
for width in range(2, 7):
    surviving = [m for m in surviving if induced_path(graph(width,m), width,6) is None]
    unresolved = [m for m in surviving if dominating_triple(graph(width,m),width) is None]
    assert control in surviving
    print("width", width, "P6-free", len(surviving), "dominating triple",
          len(surviving)-len(unresolved), "remaining", len(unresolved),
          "remaining masks (hex)", " ".join(f"{m:03x}" for m in unresolved[:150]),
          flush=True)
```
