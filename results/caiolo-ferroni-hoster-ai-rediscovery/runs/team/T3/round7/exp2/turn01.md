```python
from itertools import combinations, product
from math import comb, gcd
from fractions import Fraction

E = list(combinations(range(1, 6), 2))
U = sum(1 << E.index(e) for e in [(1, 3), (2, 3)])
V = sum(1 << E.index(e) for e in [(1, 4), (2, 4)])
TOP = (1 << len(E)) - 1
rank = {}
for s in range(TOP + 1):
    component = list(range(6))
    for j, (a, b) in enumerate(E):
        if s >> j & 1:
            ca, cb = component[a], component[b]
            component = [ca if c == cb else c for c in component]
    f = sum(1 << j for j, (a, b) in enumerate(E) if component[a] == component[b])
    rank[f] = 5 - len(set(component[1:]))
flats = sorted(rank, key=lambda f: (rank[f], f))
below = {f: [h for h in flats if h != f and h & f == h] for f in flats}
assert [sum(rank[f] == i for f in flats) for i in range(5)] == [1, 10, 25, 15, 1]

boolean = {}
for n in range(1, 9):
    row = [1]
    for mask in range(1, 1 << (n - 1)):
        j = mask.bit_length()
        row.append(comb(n, j) * boolean[j][mask ^ (1 << (j - 1))])
    boolean[n] = row

def gamma(flag_counts, d):
    h = flag_counts[:]
    for i in range(d):
        bit = 1 << i
        for mask in range(1 << d):
            if mask & bit:
                h[mask] -= h[mask ^ bit]
    assert min(h) >= 0
    g = [0] * (1 + d // 2)
    for s in range(1 << (d - 1)):
        if not (s & (s << 1)):
            g[s.bit_count()] += h[((1 << d) - 1) ^ s]
    return tuple(g)

def calculate(u, v):
    size = {f: f.bit_count() + (u-1)*(f & U).bit_count() + (v-1)*(f & V).bit_count()
            for f in flats}
    # Partition subsets by their exact graphic closure, by triangular inversion.
    exact = {}
    for f in flats:
        exact[f] = [comb(size[f], i) - sum(exact[h][i] for h in below[f]) for i in range(8)]
        assert min(exact[f]) >= 0
    for k in (2, 3, 4):
        flags = {}
        for f in flats:
            if size[f] - rank[f] < k:
                continue
            rf = k + rank[f]
            flags[f] = [1]
            for j in range(1, rf):
                subs = below[f] + [f]
                low = sum(exact[h][j] for h in subs if j < k + rank[h])
                counts = [low * b for b in boolean[j]]
                for h in below[f]:
                    if h in flags and k + rank[h] == j:
                        counts = [a + b for a, b in zip(counts, flags[h], strict=True)]
                flags[f].extend(counts)
        yield k, gamma(flags[TOP], k + 3)

grid = [*range(1, 13), 32, 128]
G = {k: {} for k in (2, 3, 4)}
for u, v in product(grid, repeat=2):
    for k, g in calculate(u, v):
        G[k][u, v] = g

def disc(g):
    if len(g) == 3:
        a, b, c = g
        return b*b - 4*a*c
    a, b, c, d = g
    return b*b*c*c - 4*d*b**3 - 4*a*c**3 - 27*a*a*d*d + 18*a*b*c*d

def certificate(rows, constants, e):
    def margin(w):
        value = lambda g: sum(a*b for a, b in zip(w, g))
        return min(map(value, rows)), min(map(value, constants))
    left = margin((1,) + (0,)*e)
    lead = margin((0,)*e + (1,))
    print("  coefficient rows (nonzero), constants, margins at zero and leading:",
          len(rows), len(constants), left, lead)
    if min(left[0], lead[0]) < 0 or min(left[1], lead[1]) <= 0:
        return
    rats = sorted(((p, q) for q in range(1, 65) for p in range(1, 65) if gcd(p, q) == 1),
                  key=lambda z: (max(z), sum(z), z))
    feasible = {1: [], -1: []}
    for p, q in rats:
        w = tuple((-p)**i * q**(e-i) for i in range(e+1))
        v0 = sum(a*b for a, b in zip(w, constants[0]))
        if not v0:
            continue
        sign = 1 if v0 > 0 else -1
        ws = tuple(sign*a for a in w)
        if all(sum(a*b for a, b in zip(ws, g)) >= 0 for g in rows):
            m = margin(ws)
            if m[1] > 0:
                feasible[sign].append((p, q, m))
    for p, q, m in feasible[-1]:
        if e == 2:
            print("  separator (-p/q, min corrected coefficient, min corrected constant):",
                  (-Fraction(p,q), *m))
            return True
        for a, b, n in feasible[1]:
            if p*b < a*q:
                print("  separators (-p/q, min corrected coefficient, min corrected constant):",
                      (-Fraction(p,q), *m), (-Fraction(a,b), *n))
                return True
    print("  no common separator sequence found")
    return False

for k, data in G.items():
    d = k + 3
    e = d // 2
    assert all(g == data[v,u] and min(g) > 0 for (u,v), g in data.items())
    md, u0, v0 = min((disc(g), u, v) for (u,v), g in data.items())
    print("k, grid size, min discriminant and parameters:", k, len(data), md, u0, v0)
    print("  gamma at (1,2), (3,5), (k+1,k+1):",
          data[1,2], data[3,5], data[k+1,k+1])
    if e == 2:
        print("  min grid b^2/(4ac):",
              min((Fraction(b*b, 4*a*c), u, v) for (u,v),(a,b,c) in data.items()))
    if md <= 0:
        print("  candidate gamma:", data[u0,v0])
    # Each parameter is either fixed at 1,...,k, or free starting at k+1.
    pieces = {}
    for A, B in product(range(1, k+2), repeat=2):
        rows = {}
        for i in range((d if A == k+1 else 0) + 1):
            for j in range((d-i if B == k+1 else 0) + 1):
                g = [0]*(e+1)
                for x, y in product(range(i+1), range(j+1)):
                    w = (-1)**(i+j-x-y)*comb(i,x)*comb(j,y)
                    for z, coeff in enumerate(data[A+x,B+y]):
                        g[z] += w*coeff
                if any(g):
                    rows[i,j] = tuple(g)
        pieces[A,B] = rows
    for (u,v), g in data.items():
        A, B = min(k+1,u), min(k+1,v)
        rows = pieces[A,B]
        assert g == tuple(sum(comb(u-A,i)*comb(v-B,j)*h[z] for (i,j),h in rows.items())
                          for z in range(e+1))
    print("  whole positive integer parameter plane:")
    ok = certificate([g for rows in pieces.values() for g in rows.values()],
                     [rows[0,0] for rows in pieces.values()], e)
    if not ok:
        print("  large quadrant alone:")
        rows = pieces[k+1,k+1]
        certificate(list(rows.values()), [rows[0,0]], e)
```
