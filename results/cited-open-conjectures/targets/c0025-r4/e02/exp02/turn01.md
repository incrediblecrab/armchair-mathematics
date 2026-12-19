```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import prod

# Q(x) = sum x_i^2 over F_3. Discriminant and spinor bits: 0 = 1, 1 = 2.
@cache
def partitions(n, least=1):
    if n == 0:
        return ((),)
    return tuple((i,) + p for i in range(least, n + 1)
                 for p in partitions(n - i, i))

def columns_squared(p):
    return sum(min(i, j) for i in p for j in p)

def sp_order(h):
    return 3**(h*h) * prod(3**(2*i) - 1 for i in range(1, h+1))

def o_order(m, disc):
    if not m:
        return 1
    h = m // 2
    if m % 2:
        return 2 * sp_order(h)
    sign = 1 if disc == h % 2 else -1
    return (2 * 3**(h*(h-1)) * (3**h - sign)
            * prod(3**(2*i) - 1 for i in range(1, h)))

def fixed_lines(r, disc, radical):
    if not r:
        return (0, 0)
    h = r // 2
    sign = (-1)**((disc + h) % 2)
    if r % 2:
        v = (3**(r-1) + sign*3**h, 3**(r-1) - sign*3**h)
    else:
        v = (3**(r-1) - sign*3**(h-1),) * 2
    return tuple(x * 3**radical // 2 for x in v)

@cache
def primary(n):
    rows = []
    for p in partitions(n):
        mult = sorted(Counter(p).items())
        if any(i % 2 == 0 and m % 2 for i, m in mult):
            continue
        dim_c = (columns_squared(p) - sum(m for i, m in mult if i % 2)) // 2
        dim_red = sum(m*(m-1)//2 if i % 2 else m*(m+1)//2 for i, m in mult)
        for bits in product(*[(0, 1) if i % 2 else (-1,) for i, m in mult]):
            label = tuple((i, m, b) for (i, m), b in zip(mult, bits))
            c = 3**(dim_c - dim_red)
            disc = r = rdisc = 0
            for i, m, b in label:
                # The outer layers are hyperbolic pairs. For odd i,
                # b labels the actual quadratic form on the middle layer.
                disc ^= ((i // 2)*m) % 2
                if i % 2:
                    disc ^= b
                    c *= o_order(m, b)
                else:
                    c *= sp_order(m // 2)
                if i == 1:
                    r, rdisc = m, b
            rows.append((label, disc, c, fixed_lines(r, rdisc, len(p)-r)))
    return rows

# Monic polynomials, constant coefficient first.
def divisible(f, h):
    a = list(f)
    for j in range(len(f)-len(h), -1, -1):
        lead = a[j+len(h)-1]
        for k, x in enumerate(h):
            a[j+k] = (a[j+k] - lead*x) % 3
    return not any(a)

def reciprocal(f):
    return tuple((c*f[0]) % 3 for c in reversed(f))

def at_minus_one(f):
    return sum((-1)**i * x for i, x in enumerate(f)) % 3

def other_pool():
    small = []
    atoms = []
    for e in range(1, 9):
        for mid in product(range(3), repeat=e-1):
            for c in (1, 2):
                f = (c,) + mid + (1,)
                fr = reciprocal(f)
                if e > 4 and (e % 2 or f != fr):
                    continue
                if any(divisible(f, h) for h in small if 2*(len(h)-1) <= e):
                    continue
                if e <= 4:
                    small.append(f)
                if e == 1 or f > fr:
                    continue
                unitary = (f == fr)
                k = e//2 if unitary else e
                spin_value = at_minus_one(f) * (1 if unitary else at_minus_one(fr)) % 3
                assert spin_value in (1, 2)
                # A nonself-reciprocal pair is split; an irreducible
                # self-reciprocal constituent has minus type in dimension 2k.
                atoms.append((f, k, unitary, (k + unitary) % 2, spin_value-1))
    bydim = {j: [] for j in range(9)}
    bydim[0] = [((), 0, 0, 1)]
    for f, k, unitary, disc, spin in sorted(atoms):
        q = 3**k
        options = []
        for j in range(1, 8//(2*k)+1):
            for p in partitions(j):
                ms = tuple(Counter(p).values())
                c = q**(columns_squared(p) - sum(m*m for m in ms))
                for m in ms:
                    c *= q**(m*(m-1)//2) * prod(
                        q**i - ((-1)**i if unitary else 1) for i in range(1, m+1))
                options.append((2*k*j, (f, p), j*disc % 2, j*spin % 2, c))
        for t in range(8, -1, -1):
            for w, key, b, s, c in options:
                if t+w <= 8:
                    bydim[t+w].extend((keys+(key,), bd^b, sd^s, cd*c)
                                      for keys, bd, sd, cd in bydim[t])
    return bydim

other = other_pool()
for d in (7, 9):
    O = o_order(d, 0)
    G = O // 4
    so_total = 0
    kept = []
    for t in range(0, d, 2):
        for neg in range(0, d-t+1, 2):  # determinant one
            pos = d-t-neg
            for lp, bp, cp, fp in primary(pos):
                for lm, bm, cm, fm in primary(neg):
                    for key, bo, spin, co in other[t]:
                        if bp ^ bm ^ bo:
                            continue
                        c = cp*cm*co
                        assert O % c == 0
                        size = O // c  # O and SO conjugacy classes coincide in odd dimension
                        so_total += size
                        # Odd-order unipotents have trivial spin. On the minus
                        # primary part spin(-I) is its quadratic discriminant.
                        if bm ^ spin:
                            continue
                        kept.append(((lp, lm, key), size, tuple(x+y for x, y in zip(fp, fm))))
    kept.sort()
    assert so_total == O//2 and sum(s for _, s, _ in kept) == G
    print("d =", d, "SO mass =", so_total, "retained mass = |Omega| =", G,
          "retained SO classes =", len(kept))
    for j in range(2):
        degree = fixed_lines(d, 0, 0)[j]
        assert max(f[j] for _, _, f in kept) == degree
        assert sum(s*f[j] for _, s, f in kept) == G  # exactly one orbit
        omitted = [i for i, (_, _, f) in enumerate(kept, 1) if f[j] == 0]
        D = sum(kept[i-1][1] for i in omitted)
        hist = Counter((O//2)//kept[i-1][1] for i in omitted)
        print("a =", j+1, "degree =", degree, "D =", D, "delta =", Fraction(D, G),
              "325D-89|Omega| =", 325*D-89*G)
        print("omitted IDs (1-based lexicographic retained-class keys):", omitted)
        print("omitted SO centralizers (order, multiplicity):", sorted(hist.items()))
```
