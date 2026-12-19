```python
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import product
from math import prod

# F4 = F2[w]/(w^2+w+1), with w encoded as 2. Addition is XOR.
M = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))

def divides(h, f):
    r = list(f)
    for i in range(len(f) - len(h), -1, -1):
        a = r[i + len(h) - 1]
        if a:
            for j, b in enumerate(h):
                r[i + j] ^= M[a][b]
    return not any(r)

def irreducibles(q, limit):
    polys = []
    for d in range(1, limit + 1):
        small = [h for h in polys if 2 * (len(h) - 1) <= d]
        for c in product(range(q), repeat=d):
            f = c + (1,)
            if c[0] and not any(divides(h, f) for h in small):
                polys.append(f)
    return polys

@cache
def partitions(n, cap):
    if n == 0:
        return ((),)
    return tuple((j,) + tail for j in range(min(n, cap), 0, -1)
                 for tail in partitions(n - j, j))

def forms(polys, n, start=0):
    if not n:
        yield ()
        return
    for i in range(start, len(polys)):
        f = polys[i]
        d = len(f) - 1
        if d > n:
            break
        for k in range(1, n // d + 1):
            for tail in forms(polys, n - d * k, i + 1):
                for p in partitions(k, k):
                    yield ((f, p),) + tail

@cache
def binary_image(f):
    bar = tuple(M[a][a] for a in f)
    if f == bar:
        return f, 2
    h = [0] * (2 * len(f) - 1)
    for i, a in enumerate(f):
        for j, b in enumerate(bar):
            h[i + j] ^= M[a][b]
    assert set(h) <= {0, 1}
    return tuple(h), 1

def restrict(form):
    blocks = defaultdict(list)
    for f, p in form:
        h, copies = binary_image(f)
        blocks[h].extend(p * copies)
    return tuple((h, tuple(sorted(blocks[h], reverse=True)))
                 for h in sorted(blocks, key=lambda x: (len(x), x)))

@cache
def local_centralizer(d, p):
    q = 2**d
    mult = Counter(p)
    e = sum(sum(t >= j for t in p)**2 for j in range(1, max(p) + 1))
    e -= sum(v * (v + 1) // 2 for v in mult.values())
    return q**e * prod(q**j - 1 for v in mult.values() for j in range(1, v + 1))

binary = irreducibles(2, 12)
quaternary = irreducibles(4, 6)
print("m | ambient classes | linear classes | overlap classes | Frobenius-only classes"
      " | missing classes | Frobenius-only ambient mass | delta | decimal delta")

for m in (3, 4, 5, 6):
    n = 2 * m
    order = prod(2**n - 2**i for i in range(n))
    linear = {restrict(t) for t in forms(quaternary, m)}
    # A cyclic norm block f(X)^j gives one block f(X^2)^j = f(X)^(2j).
    frob = {tuple((f, tuple(2*j for j in p)) for f, p in t)
            for t in forms(binary, m)}
    ambient = set(forms(binary, n))
    assert linear | frob <= ambient
    sizes = Counter()
    missing = []
    for t in ambient:
        L, F = t in linear, t in frob
        assert L == all(v % 2 == 0 for f, p in t if (len(f)-1) % 2
                        for v in Counter(p).values())
        assert F == all(j % 2 == 0 for f, p in t for j in p)
        z = prod(local_centralizer(len(f)-1, p) for f, p in t)
        size, remainder = divmod(order, z)
        assert not remainder
        sizes[L, F] += size
        if not (L or F):
            missing.append((t, z))
    assert sum(sizes.values()) == order
    added = Fraction(sizes[False, True], order)
    delta = Fraction(sizes[False, False], order)
    if m == 3:
        assert added == Fraction(461, 4096)
    print(m, len(ambient), len(linear), len(linear & frob), len(frob - linear),
          len(missing), added, delta, f"{float(delta):.9f}", sep=" | ")
    if delta < Fraction(89, 325):
        print("COUNTEREXAMPLE: (unmarked form, centralizer order); coefficients low first")
        for record in sorted(missing):
            print(record)
```
