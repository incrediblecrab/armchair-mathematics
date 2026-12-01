```python
from itertools import product
from math import comb
import numpy as np

def canon(b):
    return min(a[i:] + a[:i] for a in (b, b[::-1]) for i in range(7))

rows = {}
for line in """0000000 715 44452 190791 53276
0000001 313 17895 73318 19760
0000011 112 6354 25956 6988
0000101 133 7118 28133 7382
0000111 39 2223 9068 2433
0001001 136 7161 28035 7304
0001011 47 2493 9810 2569
0001111 13 744 3023 808
0010011 48 2503 9761 2537
0010101 56 2810 10719 2740
0010111 16 850 3333 868
0011011 16 836 3272 854
0011111 4 228 920 244
0101011 19 959 3671 942
0101111 5 270 1062 277
0110111 5 264 1037 271
0111111 1 57 230 61
1111111 0 0 0 0""".splitlines():
    b, *v = line.split()
    rows[tuple(map(int, b))] = tuple(map(int, v))

P = np.empty((2,)*7 + (4,), dtype=object)
for b in product(range(2), repeat=7):
    P[b] = rows[canon(b)]

def eval_grid(poly, points):
    for axis in range(7):
        a = np.moveaxis(poly, axis, 0)
        def horner(x):
            if x == 0:
                return a[0]
            v = a[-1]
            for c in a[-2::-1]:
                v = v*x + c
            return v
        poly = np.stack([horner(x) for x in points], axis=axis)
    return poly

def disc(g):
    a, b, c, d = (g[..., j] for j in range(4))
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

shifts = (0, 1, 6, 62)
g = eval_grid(P, shifts)
delta = disc(g)
def extremum(v, fn):
    ix = np.unravel_index(fn(v), v.shape)
    return v[ix], tuple(2 + shifts[i] for i in ix)

print("Grid tuples, dihedral orbits, distinct G:",
      delta.size, len({canon(b) for b in product(shifts, repeat=7)}),
      len(set(map(tuple, g.reshape(-1,4)))))
print("Grid min and max discriminant:",
      extremum(delta, np.argmin), extremum(delta, np.argmax))
if np.any(delta < 0):
    ix = tuple(np.argwhere(delta < 0)[0])
    print("Counterexample:", tuple(2+shifts[i] for i in ix), tuple(g[ix]), delta[ix])
for distance in (1, 2, 3):
    ix = tuple(int(i in (0, distance)) for i in range(7))
    print("Two threes at distance", distance, "G:", tuple(g[ix]))

# Degree <= 4 per shifted variable. Convert values at 0,...,4 to
# ordinary monomial coefficients, one axis at a time, via falling factorials.
E = disc(eval_grid(P, range(5)))
for axis in range(7):
    a, b, c, d, e = np.moveaxis(E, axis, 0)
    u = b-a
    v = c-2*b+a
    w = d-3*c+3*b-a
    z = e-4*d+6*c-4*b+a
    assert np.all(v % 2 == 0) and np.all(w % 6 == 0) and np.all(z % 24 == 0)
    v, w, z = v//2, w//6, z//24
    E = np.stack([a, u-v+2*w-6*z, v-3*w+11*z, w-6*z, z], axis=axis)
assert np.array_equal(eval_grid(E, shifts), delta)
print("Shifted discriminant positive, zero, negative counts:",
      *(int(np.count_nonzero(s)) for s in (E>0, E==0, E<0)))
print("Constant, least positive, largest, coefficient sum:",
      E[(0,)*7], min(E[E>0]), E.max(), E.sum())
nonzero = np.argwhere(E != 0)
print("Maximum total degree:", int(nonzero.sum(axis=1).max()))
if np.any(E<0):
    ix = tuple(np.argwhere(E<0)[0])
    print("Negative coefficient:", ix, E[ix])

# Smaller independent sign certificate: test every monomial of G at
# fixed rational cuts. Report numerator extrema, scaled by denominator^3.
for p, q in [(-4,1), (-1,1), (-1,8), (0,1)]:
    def numerator(row):
        return sum(c*p**j*q**(3-j) for j,c in enumerate(row))
    nums = [numerator(row) for row in rows.values() if any(row)]
    print("Cut", (p,q), "constant, min/max nonzero-row numerators:",
          numerator(rows[(0,)*7]), min(nums), max(nums))
base = rows[(0,)*7]
print("All-twos H*, ascending:",
      [sum(base[j]*comb(6-2*j, k-j) for j in range(4) if j <= k <= 6-j)
       for k in range(7)])
```
