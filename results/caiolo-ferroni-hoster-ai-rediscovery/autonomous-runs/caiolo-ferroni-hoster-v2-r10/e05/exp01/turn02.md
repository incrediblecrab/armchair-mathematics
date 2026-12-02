```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations

edges = list(combinations(range(4), 2))
graphic = {}
for m in range(64):
    blocks = [{i} for i in range(4)]
    for i, (u, v) in enumerate(edges):
        if m >> i & 1:
            U, V = (next(b for b in blocks if z in b) for z in (u, v))
            if U != V:
                blocks.remove(V)
                U.update(V)
    closure = sum(1 << i for i, (u, v) in enumerate(edges)
                  if any(u in b and v in b for b in blocks))
    if m == closure:
        graphic[m] = 4 - len(blocks)
assert len(graphic) == 15

def qrank(t):
    return t[0] + t[2] + t[3]

def gamma_from_H(h):
    A = h[0]
    B = h[1] - 5*A
    C = h[2] - 10*A - 3*B
    assert h == (A, 5*A+B, 10*A+3*B+C, 10*A+3*B+C, 5*A+B, A)
    return A, B, C

def compute(a):
    lm = (1 << a) - 1
    flat = {(e | l << 6 | b << (6+a)):
            (graphic[e], e.bit_count(), min(2, l.bit_count()), b.bit_count())
            for e in graphic for l in [0, lm] + [1 << i for i in range(a)]
            for b in range(16)}
    rep = {t: m for m, t in flat.items()}
    freq = Counter(flat.values())
    types = sorted((t for t in rep if qrank(t) < 9), key=lambda t: (qrank(t), t))
    r = {t: min(qrank(t), 5) for t in types}
    mu, H = {}, {}

    # Rows are upper types; entries sum over lower flats of a given type.
    # In chi^rev[u,v], a strict intermediate w contributes
    # mu[u,w]*(x^(rw-ru)-x^(rv-ru)), after eliminating mu[u,v].
    # Divide by x-1, sign-twist, then multiply by H[0,u] in the inversion.
    @cache
    def weight(R, w):
        out = [0]*R
        for u, val in mu[w].items():
            s = (-1)**(R-r[u]+1) * val
            for j in range(r[w]-r[u], R-r[u]):
                for k, h in enumerate(H[u]):
                    out[j+k] += s*h
        return tuple(out)

    def combine(R, counts):
        out = [0]*R
        for w, n in counts.items():
            for j, v in enumerate(weight(R, w)):
                out[j] += n*v
        return tuple(out)

    for t in types:
        f = rep[t]
        lower = Counter(u for m, u in flat.items()
                        if qrank(u) <= 4 and m != f and m & f == m)
        row = Counter({t: 1})
        for w, n in lower.items():
            for u, z in mu[w].items():
                row[u] -= n*z
        mu[t] = row
        H[t] = combine(r[t], lower) if r[t] else (1,)

    base = combine(6, {t: freq[t] for t in types if qrank(t) <= 5})
    shift = {}
    for t in types:
        if qrank(t) >= 6:
            f = rep[t]
            removed = Counter(u for m, u in flat.items() if qrank(u) == 5 and m & f == m)
            shift[t] = tuple(x-y for x, y in zip(weight(6, t), combine(6, removed)))
    return flat, base, shift

def setbits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def feasible(flat):
    fs = sorted((m for m, t in flat.items() if 6 <= qrank(t) <= 8),
                key=lambda m: (flat[m], m))
    ts = [flat[m] for m in fs]
    adj = [sum(1 << j for j in range(i+1, len(fs))
               if qrank(flat[f & fs[j]]) <= 4) for i, f in enumerate(fs)]
    keys = {()}
    for i, t in enumerate(ts):
        keys.add((t,))
        for j in setbits(adj[i]):
            p = (t, ts[j])
            keys.add(p)
            keys.update(p + (ts[k],) for k in setbits(adj[i] & adj[j]))
    return keys

data = {}
for a in (3, 5, 7):
    flat, base, shift = compute(a)
    if a == 3:
        # Three selected flats can specify at most three distinct line singletons.
        # Thus their equality patterns, and hence compatibility, persist for a >= 3.
        keys = feasible(flat)
        print("feasible multisets by size:", sorted(Counter(map(len, keys)).items()))
    data[a] = {}
    best = None
    for p in keys:
        h = tuple(z + sum(shift[t][j] for t in p) for j, z in enumerate(base))
        A, B, C = data[a][p] = gamma_from_H(h)
        assert min(A, B, C) > 0
        row = (Fraction(B*B-4*A*C, B*B), p, (A, B, C), h)
        if best is None or row < best:
            best = row
    print("a, kernel-inversion minimum, types, G, H:", a, *best, flush=True)

# For fixed type, flag counts are affine in a: any chain in the line
# projection either uses no singleton or uses just one distinct singleton.
# The same holds for flags through an installed coatom and flags removed.
def margins(g):
    A, B, C = g
    return A, C, 2*B-4*A-C  # G(0), leading coefficient, -4G(-1/2)

intercepts, slopes = [], []
for p in keys:
    u, v, w = (margins(data[a][p]) for a in (3, 5, 7))
    assert all(z-y == y-x and (y-x) % 2 == 0 for x, y, z in zip(u, v, w))
    intercepts.append(u)
    slopes.append(tuple((y-x)//2 for x, y in zip(u, v)))
print("coordinatewise minimum margins at 3:", tuple(map(min, zip(*intercepts))))
print("coordinatewise minimum slopes per additional line point:", tuple(map(min, zip(*slopes))))
```
