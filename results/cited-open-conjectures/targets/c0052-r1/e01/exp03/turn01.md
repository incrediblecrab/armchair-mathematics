```python
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement
from math import comb

# x = even degree/even level, y = even degree/odd level, z = odd degree.
# Removing the last new child gives X=x+uYZ, Y=y+uXZ, Z=z+uXY.
# Homogeneity lets us store only the exponents of y,z.
unit = ((0, 0), (1, 0), (0, 1))

def product_into(out, left, right):
    for (b, c), v in left.items():
        for (f, g), w in right.items():
            out[b + f, c + g] += v * w

@cache
def vertex(h, r):
    if r == 0:
        return Counter({unit[h]: 1})
    j, k = [v for v in range(3) if v != h]
    out = Counter()
    for s in range(r):
        product_into(out, vertex(j, s), vertex(k, r - 1 - s))
    return out

@cache
def occupied(types, r):
    if not types:
        return Counter({(0, 0): 1}) if r == 0 else Counter()
    out = Counter()
    for s in range(1, r - len(types) + 2):
        product_into(out, vertex(types[0], s), occupied(types[1:], r - s))
    return out

@cache
def patterns(r):
    out = []
    for q in range(1, r + 1):
        for types in combinations_with_replacement(range(3), q):
            x, y, z = (types.count(h) for h in range(3))
            deltas = [(b - y, c - z, v) for (b, c), v in occupied(types, r).items()]
            assert all(db + dc >= 0 for db, dc, _ in deltas)
            out.append((x, y, z, deltas))
    return out

def insert(F, n, r):
    # n is the old vertex count, including the root.
    out = Counter()
    for (b, c), v in F.items():
        a = n - b - c
        for x, y, z, deltas in patterns(r):
            if x > a or y > b or z > c:
                continue
            ways = v * comb(a, x) * comb(b, y) * comb(c, z)
            for db, dc, w in deltas:
                if b + c + db + dc <= 14:
                    out[b + db, c + dc] += ways * w
    if n + r <= 14:
        assert sum(out.values()) == sum(F.values()) * (n * comb(n + 2*r, r) // (n + 2*r))
    assert all(v == out[c, b] and b % 2 == c % 2 == (n+r-1) % 2
               for (b, c), v in out.items())
    return out

def shifted(p):
    # Descending coefficients of G(v), v=t+1/t+2.
    if len(p) == 7:
        a, b, c, e = p[:4]
        return (a, b-6*a, c-4*b+9*a, e-2*c+2*b-2*a)
    if len(p) == 5:
        a, b, c = p[:3]
        return (a, b-4*a, c-2*b+2*a)
    if len(p) == 3:
        return (p[0], p[1]-2*p[0])
    assert len(p) == 1
    return tuple(p)

def discriminant(g):
    if len(g) == 4:
        a, b, c, e = g
        return b*b*c*c - 4*a*c**3 - 4*b**3*e - 27*a*a*e*e + 18*a*b*c*e
    if len(g) == 3:
        a, b, c = g
        return b*b - 4*a*c
    return 1

for order in ((2, 3), (3, 2)):
    F, n = Counter({(0, 0): 1}), 1
    counts, first_bad, margins = Counter(), {}, {}
    for k in range(1, 201):
        for r in order:
            F = insert(F, n, r)
            n += r
        if k < 3:
            continue
        N = n - 1
        for d in (4, 6):
            i = N//2 - d
            ee = 2*i + n % 2
            S = n - ee
            assert S == 2*d + 2*(N % 2) <= 14
            p = [F[b, S-b] for b in range(N % 2, S+1, 2)]
            assert len(p) == d+1 and p == p[::-1]
            if not any(p):
                counts[d, "zero polynomial"] += 1
                continue
            row = p[:]
            while p[0] == 0:
                p = p[1:-1]
            g = shifted(p)
            D = discriminant(g)
            if D < 0 or min(g) < 0:
                counts[d, "FAIL"] += 1
                if d not in first_bad:
                    first_bad[d] = (k, i, row, g, (D > 0) - (D < 0))
            elif D > 0 and min(g) > 0 and row[0] > 0:
                counts[d, "simple negative roots"] += 1
            else:
                counts[d, "real including degeneracy"] += 1
            if len(g) in (3, 4):
                den = g[1]**2 if len(g) == 3 else (g[1]*g[2])**2
                if den and (d not in margins or D*margins[d][1] < margins[d][0]*den):
                    margins[d] = (D, den, k)
            if k == 3:
                print("sample order,k,i,P,G:", order, k, i, row, g)
    print("order, counts:", order, dict(counts))
    for d, (num, den, k) in margins.items():
        print("d, minimizing k, floor(10^6 * normalized discriminant):",
              d, k, 10**6*num//den)
    for d, result in first_bad.items():
        print("COUNTEREXAMPLE order,d,(k,i,P,G,disc sign):", order, d, result)
```
