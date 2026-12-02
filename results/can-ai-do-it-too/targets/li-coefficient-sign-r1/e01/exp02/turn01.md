```python
from collections import Counter
from functools import lru_cache

def balanced_types(n):
    for q in range(n // 2, 0, -1):
        k, r = divmod(n, q)
        yield (k + 1,) * r + (k,) * (q - r)

def types(n, cap):
    if n == 0:
        yield ()
    for k in range(min(n, cap), 1, -1):
        for rest in types(n - k, k):
            yield (k,) + rest

def packing_test(a, b, c):
    n = 2 + a + b + c
    w = a + 1
    rows = sum(1 << (w * y) for y in range(b + 1))
    box = rows * ((1 << w) - 1)
    # Bit x+w*y represents loads x,y on the a-leg and b-leg.
    xdest = [rows * ((1 << w) - (1 << k)) for k in range(a + 1)]

    @lru_cache(None)
    def final_mask(M):
        return sum(1 << (x + w*y) for x in range(a + 1) for y in range(b + 1)
                   if n - M - x - y <= c)

    def fits(p):
        M = p[0]  # remove one largest part for the center
        if n - M <= c:
            return True
        d = 1
        for k in p[1:]:
            dx = ((d << k) & xdest[k]) if k <= a else 0
            dy = ((d << (w*k)) & box) if k <= b else 0
            d |= dx | dy  # unchanged bit assigns k to the c-leg
        return bool(d & final_mask(M))
    return fits

totals = Counter()
for n in range(22, 46):
    screen = tuple(balanced_types(n))
    screen_set = set(screen)
    rest = None
    tested = after_screen = 0
    hits, late_failures = [], []
    obstructions = Counter()
    for a in range(2, n):
        for b in range(a, n):
            c = n - 2 - a - b
            if c < max(b, n // 2):
                break
            tested += 1
            fits = packing_test(a, b, c)
            missing = next((p for p in screen if not fits(p)), None)
            if missing is None:
                after_screen += 1
                if rest is None:
                    rest = [p for p in types(n, n) if p not in screen_set]
                missing = next((p for p in rest if not fits(p)), None)
                if missing is None:
                    hits.append((a, b, c))
                else:
                    late_failures.append(((a, b, c), missing))
            if missing is not None:
                obstructions[missing] += 1
    assert sum(obstructions.values()) + len(hits) == tested
    totals.update(tested=tested, after_screen=after_screen, CPET=len(hits))
    print(n, "tested", tested, "pass_balanced", after_screen, "CPET", hits,
          "distinct_obstructions", len(obstructions))
    if late_failures:
        print("  first nonbalanced obstruction:", late_failures[0])
    if hits:
        print("  singleton-free types per hit:", len(screen) + len(rest))
print("TOTAL", dict(totals))
```
