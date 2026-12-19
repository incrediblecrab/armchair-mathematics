```python
from fractions import Fraction
from math import prod
import numpy as np

# Enumerate GL_4(2) by encoding the four columns as four-bit integers.
v = np.arange(16, dtype=np.uint8)
codes = np.arange(1 << 16, dtype=np.uint32)
images = np.zeros((len(codes), 16), dtype=np.uint8)
for i in range(4):
    column = ((codes >> (4*i)) & 15).astype(np.uint8)
    images ^= column[:, None] * ((v >> i) & 1)
G = images[np.all(images[:, 1:] != 0, axis=1)]
square = np.take_along_axis(G, G, axis=1)
assert len(G) == 20160

# Each embedded field has precisely two generators T, T^2 satisfying
# T^2 + T + I = 0. Test fixation of their unordered pair.
roots = G[np.all((square ^ G) == v, axis=1)]
fields = [t for t in roots if t.tobytes() < t[t].tobytes()]
fixed = np.zeros(len(G), dtype=np.int16)
for t in fields:
    gt = G[:, t]
    fixed += np.all(gt == t[G], axis=1) | np.all(gt == t[t][G], axis=1)
assert len(roots) == 2 * len(fields) and fixed.sum() == len(G)

# In characteristic two, ker(g^2-I) = ker((g-I)^2). Its dimension
# is one exactly when 1 has algebraic multiplicity one.
event = np.count_nonzero(square == v, axis=1) == 2
hits = int(np.count_nonzero(fixed[event]))
derangements = int(np.count_nonzero(fixed == 0))
print("m=2: group order, fields, event size, event elements fixing a field, derangements, delta")
print(len(G), len(fields), int(event.sum()), hits, derangements,
      Fraction(derangements, len(G)))
assert hits == 0

def no_one(d):
    return sum(Fraction((-1)**j, prod(2**i - 1 for i in range(1, j + 1)))
               for j in range(d + 1))

assert Fraction(int(event.sum()), len(G)) == no_one(3)
for m in range(2, 6):
    print("m =", m, "exact multiplicity-one proportion =", no_one(2*m - 1))
print("minimum bound minus target =", no_one(3) - Fraction(89, 325))
```
