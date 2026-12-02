```python
from collections import Counter, deque
from fractions import Fraction
from math import factorial, prod

V = [v for v in range(512) if v.bit_count() % 2 == 0]
X = tuple(sorted(511 ^ (1 << i) for i in range(9)))
roots = [u for u in V if u.bit_count() % 4 == 2]

def symmetry(v, u):
    return v ^ u if (v & u).bit_count() % 2 else v

# Orthogonal symmetries have Dickson invariant 1. Products s_u s_a
# with one fixed a generate the even products, since s_u s_v=(s_u s_a)(s_a s_v).
a = 3
gens = [[symmetry(symmetry(v, a), u) for v in range(512)] for u in roots if u != a]
orbit, queue = {X}, deque([X])
while queue:
    frame = queue.popleft()
    for g in gens:
        image = tuple(sorted(g[v] for v in frame))
        if image not in orbit:
            orbit.add(image)
            queue.append(image)

H = factorial(9) // 2
G = 2**12 * (2**4 - 1) * prod(2**(2*i) - 1 for i in (1, 2, 3))
print("orbit size:", len(orbit), "group order:", G, "stabilizer order:", H)
assert len(orbit) * H == G

def partitions(n, cap):
    if n == 0:
        yield ()
    for k in range(min(n, cap), 0, -1):
        for rest in partitions(n-k, k):
            yield (k,) + rest

def fixed_frames(p):
    image = [sum(1 << p[i] for i in range(9) if v & (1 << i)) for v in range(512)]
    return sum(all(image[v] in frame for v in frame) for frame in orbit)

swap = (1, 0, 2, 3, 4, 5, 6, 7, 8)
S = Fraction(0)
class_mass = 0
print("cycle type | size per A9 class | fixed frames for each class")
for lam in partitions(9, 9):
    if (9 - len(lam)) % 2:
        continue
    p, start = [], 0
    for k in lam:
        p.extend([*range(start+1, start+k), start])
        start += k
    reps = [p]
    if all(k % 2 for k in lam) and len(lam) == len(set(lam)):
        reps.append([swap[p[swap[i]]] for i in range(9)])
    z = prod(k**m * factorial(m) for k, m in Counter(lam).items())
    size = factorial(9) // (z * len(reps))
    fs = [fixed_frames(rep) for rep in reps]
    print(lam, size, fs, sep=" | ")
    if lam == (1,)*9:
        assert fs == [len(orbit)]
    for f in fs:
        class_mass += size
        S += Fraction(size, H*f)

assert class_mass == H and (G*S).denominator == 1
delta = 1 - S
print("nonderangements:", G*S, "S:", S)
print("derangements:", G*delta, "delta:", delta)
print("delta - 89/325:", delta - Fraction(89, 325))
print("counterexample (325*S > 236):", 325*S > 236)
```
