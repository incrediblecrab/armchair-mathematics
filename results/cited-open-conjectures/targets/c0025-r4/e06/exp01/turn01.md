```python
from collections import Counter
from fractions import Fraction
from math import factorial, prod

def symmetry(v, x):
    return x ^ v if (x & v).bit_count() % 2 else x

# With t = s_3, the generators s_v t generate every even product:
# s_v s_w = (s_v t)(s_w t)^(-1).
t = [symmetry(3, x) for x in range(512)]
gens = [tuple(symmetry(v, y) for y in t)
        for v in range(512) if v.bit_count() % 4 == 2]
F = tuple(sorted(511 ^ (1 << i) for i in range(9)))
frames, seen = [F], {F}
for frame in frames:
    for g in gens:
        image = tuple(sorted(g[x] for x in frame))
        if image not in seen:
            seen.add(image)
            frames.append(image)
n = len(frames)
print("orbit size:", n)
assert n == 960

def partitions(n, cap):
    if n == 0:
        yield ()
    for k in range(min(n, cap), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest

def representative(parts):
    p, start = [], 0
    for k in parts:
        p.extend(start + (i + 1) % k for i in range(k))
        start += k
    return p

def fixed_frames(p):
    image = [0] * 512
    for x in range(1, 512):
        bit = x & -x
        image[x] = image[x ^ bit] | (1 << p[bit.bit_length() - 1])
    return sum(tuple(sorted(image[x] for x in frame)) == frame for frame in frames)

tau = [1, 0, 2, 3, 4, 5, 6, 7, 8]
H = factorial(9) // 2
hist = Counter()
print("cycle type, A9 class size, fixed frames (one row per class)")
for parts in partitions(9, 9):
    if (9 - len(parts)) % 2:
        continue
    z = prod(k**m * factorial(m) for k, m in Counter(parts).items())
    size = factorial(9) // z
    p = representative(parts)
    reps = [p]
    if len(set(parts)) == len(parts) and all(k % 2 for k in parts):
        size //= 2
        reps.append([tau[p[tau[i]]] for i in range(9)])
    for h in reps:
        f = fixed_frames(h)
        assert f > 0 and (parts != (1,) * 9 or f == n)
        hist[f] += size
        print(parts, size, f)

assert sum(hist.values()) == H
# An element fixing f frames occurs in exactly f frame stabilizers.
assert all(n * m % f == 0 for f, m in hist.items())
G = n * H
P = sum(Fraction(m, f) for f, m in hist.items()) / H
D = G - sum(n * m // f for f, m in hist.items())
assert Fraction(D, G) == 1 - P
print("stabilizer histogram (fixed frames, elements):", sorted(hist.items()))
print("|G| =", G, "D =", D, "P =", P, "delta =", Fraction(D, G))
print("delta - 89/325 =", Fraction(D, G) - Fraction(89, 325))
print("325D - 89|G| =", 325 * D - 89 * G)
```
