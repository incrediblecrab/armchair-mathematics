```python
from itertools import product
from collections import Counter
from math import comb, prod

# Fix all four fiber totals at t=L/4 and use no fourth-site lights.
# Test whether switches in blocks of d/2 solve this for every U mod 2.
bits = list(product(range(2), repeat=3))
classes = Counter()
slice_counts = {}
for U in product(bits, repeat=3):  # columns
    def image(y):
        return tuple(sum(y[i]*U[i][j] for i in range(3)) for j in range(3))

    images = {tuple(a % 2 for a in image(b)): b for b in bits}
    if len(images) != 8:
        continue
    e = images[(1, 1, 1)]
    r = sum(e)
    classes[r] += 1
    for d, k in product((8, 16, 32), (1, 3)):
        q = 2*d
        t = k*d//2
        y = tuple((d//2)*b for b in e)
        z = tuple(t-a for a in y) + (t,)
        X, Y, Z = image(y)
        assert all(0 <= a < d for a in y) and all(0 <= a < q for a in z)
        assert sum(z)+sum(y) == k*q
        assert (2*t+2*X) % q == (2*t+2*Y) % q == (t+Z) % d == 0
        weight = prod(comb(d-1,a) for a in y)*prod(comb(q-1,a) for a in z)
        assert weight == comb(q-1,t)**(4-r)*(comb(d-1,d//2)*comb(q-1,t-d//2))**r
        if d == 8:
            # Independently enumerate the entire fixed-t, no-fourth-light slice.
            fitting = []
            for u in product(range(min(t,d-1)+1), repeat=3):
                X, Y, Z = image(u)
                if (2*t+2*X) % q == (2*t+2*Y) % q == (t+Z) % d == 0:
                    fitting.append(u)
            assert fitting == [y]
            assert slice_counts.setdefault((k,r),weight) == weight

print("invertible parity classes by switch weight:", sorted(classes.items()))
for k in (1,3):
    print("d=8, L=",16*k,"exact balanced/no-fourth-light indexed counts by weight:",
          [slice_counts[k,r] for r in (1,2,3)])
```
