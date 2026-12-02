```python
from collections import Counter
from itertools import product
from math import isqrt

axes = [(1, j, k) for j, k in product((1, -1), repeat=2)]

def dot(a, b):
    return sum(x*y for x, y in zip(a, b))

def numerator(a, b):
    return tuple(2*dot(a, b)*x - 3*y for x, y in zip(a, b))

def mod5_image(a, b):
    return tuple(2*x % 5 for x in numerator(a, b))  # 2 = 1/3 mod 5

def moves(b):
    for a in axes:
        v = numerator(a, b)
        assert dot(v, v) == 9*dot(b, b)
        assert all(x % 3 == 0 for x in v) == (dot(a, b) % 3 == 0)
        if dot(a, b) % 3 == 0:
            yield a, tuple(x//3 for x in v)

def good(b):
    return any(x % 5 == 0 for x in b)

print("H_(1,1,-1)(1,1,1) mod 5:", mod5_image((1,1,-1), (1,1,1)))
for s in product((1, -1), repeat=3):
    parallel = [a for a in axes if abs(dot(a, s)) == 3]
    assert [a for a in axes if not good(mod5_image(a, s))] == parallel

hist = Counter()
for b in product(range(15), repeat=3):
    t = dot(b, b)
    if t % 5 != 2 or good(b) or all(x % 3 == 0 for x in b):
        continue
    assert all(x % 5 in (2, 3) for x in b)
    s = tuple(1 if x % 5 == 2 else -1 for x in b)
    images = list(moves(b))
    successes = sum(good(v) for _, v in images)
    hist[t % 3, len(images), successes] += 1
    if t % 3 == 2:
        assert len(images) == 2 and successes >= 1
    if t % 3 == 0:
        aligned = len({x*y % 15 for x, y in zip(s, b)}) == 1
        assert len(images) == 1 and (successes == 0) == aligned

print("(t mod 3, integral axes, successful axes) -> number of bad residue triples mod 15")
for key, count in sorted(hist.items()):
    print(key, count)

# A squarefree shell containing a vector whose unique half-turn stays bad.
n = 29
t = 20*n + 2
assert t == 2*3*97
print("n =", n, "t =", t, "; all norm triples up to signs and permutations:")
for x in range(isqrt(t//3) + 1):
    for y in range(x, isqrt((t-x*x)//2) + 1):
        r = t - x*x - y*y
        z = isqrt(r)
        if z*z == r:
            b = (x, y, z)
            print(b, "already good" if good(b) else "bad", "moves:", list(moves(b)))

x, y, z = -2, -1, -2
p = x*(5*x+1) + y*(5*y+1)//2 + z*(5*z+1)//2
assert p == n
print("P witness:", (x, y, z), "->", p)
```
