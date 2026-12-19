```python
from itertools import combinations
from collections import Counter
from math import comb
from random import Random
from hashlib import sha256
import json

N = 27
ALL = (1 << N) - 1
def rot(x, t):
    return ((x << t) & ALL) | (x >> (N - t))

# Since 10 is invertible mod 27, every translation orbit has exactly
# one member with coordinate sum zero. Its last coordinate is forced.
units = [a for a in range(N) if a % 3]
images = [[1 << (a*i % N) for i in range(N)] for a in units]
seen = set()
reps = {}
classes, objects = Counter(), Counter()
for I in combinations(range(26), 9):
    k = -sum(I) % N
    if k <= I[-1]:
        continue
    D = I + (k,)
    m = sum(1 << i for i in D)
    if m in seen:
        continue
    orb = {sum(im[i] for i in D) for im in images}
    seen.update(orb)
    m = min(orb)
    h = max((m & rot(m, t)).bit_count() for t in range(1, 14))
    classes[h] += 1
    objects[h] += N * len(orb)
    if h >= 6:
        reps[m] = h
assert len(seen)*N == sum(objects.values()) == comb(N, 10)
print("maximum overlap : (affine classes, labeled hosts)",
      {h: (classes[h], objects[h]) for h in sorted(classes)}, flush=True)

def independent(C, I):
    piv = [0]*10
    for i in I:
        x = C[i]
        while x:
            k = x.bit_length()-1
            if not piv[k]:
                piv[k] = x
                break
            x ^= piv[k]
        else:
            return False
    return True

def shifts(m):
    D = [i for i in range(N) if m >> i & 1]
    return [tuple((i+t) % N for i in D) for t in range(N)]

# First try a subfamily of the proposed certificates with u=4, v=3.
# The action T of +3 below satisfies T^3(a,b)=(a,omega*b).
# On three F4 digits it acts as (c0,c1,c2) -> (omega*c2,c0,c1).
omega = (0, 2, 3, 1)
def columns(seed):
    rng = Random(27000000 + seed)
    C = [rng.randrange(16) | (rng.randrange(1,64) << 4) for _ in range(3)]
    for i in range(24):
        x = C[i]
        lo = x & 3
        a = (omega[lo] if seed & 1 else lo) | (omega[x >> 2 & 3] << 2)
        b = omega[x >> 8] | ((x >> 4 & 15) << 2)
        C.append(a | (b << 4))
    return C

todo = {m: shifts(m) for m in sorted(reps)}
witness = {}
for seed in range(1024):
    if not todo:
        break
    C = columns(seed)
    for m, H in list(todo.items()):
        if all(independent(C, H[t]) for t in range(3)):
            # Audit the shortcut against all actual translates.
            assert all(independent(C, I) for I in H)
            witness[m] = (seed, C[:9])
            del todo[m]
    if seed in (15, 63, 255, 1023):
        print("pool size", seed+1, "certified", len(witness),
              "remaining", len(todo), flush=True)

digest = sha256(json.dumps(sorted(witness.items()), separators=(',', ':')).encode()).hexdigest()
print("certificates by overlap", dict(sorted(Counter(reps[m] for m in witness).items())),
      "full host ranks checked", 27*len(witness), "certificate SHA256", digest)
if witness:
    m = max(witness, key=lambda m: (witness[m][0], m))
    print("latest first-success example: D, (seed, nine packed labels)",
          [i for i in range(N) if m >> i & 1], witness[m])
print("unresolved count", len(todo), "first 100 normalized masks", list(todo)[:100])
```
