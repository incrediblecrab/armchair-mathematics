```python
from collections import Counter
from fractions import Fraction
from functools import cache
from math import comb, factorial, prod

@cache
def parts(n, lo=1):
    if n == 0:
        return ((),)
    return tuple((i,) + tail for i in range(lo, n + 1)
                 for tail in parts(n - i, i))

@cache
def splits(n):
    return tuple((p, factorial(n) // (
        prod(factorial(i) for i in p) *
        prod(factorial(v) for v in Counter(p).values())))
        for p in parts(n))

@cache
def refine_nonzero(p):
    if not p:
        return {(): 1}
    out = Counter()
    for a, c in refine_nonzero(p[:-1]).items():
        for b, w in splits(p[-1]):
            out[tuple(sorted(a + b))] += c * w
    return out

def incidence(r, singleton):
    types = sorted(((z, p) for z in range(r + 1) if z != 1 or singleton
                    for p in parts(r - z)), key=lambda t: -len(t[1]))
    idx = {t: i for i, t in enumerate(types)}
    rows = []
    for z, p in types:
        row = Counter()
        for u in range(z + 1):
            if u == 1 and not singleton:
                continue
            for b, w in splits(z - u):
                e = z - u - len(b)
                for a, c in refine_nonzero(p).items():
                    q = tuple(sorted(a + b))
                    gap = len(q) - len(p)
                    if gap:
                        row[gap, idx[u, q], e] += comb(z, u) * w * c
                    else:
                        assert (u, q, e, w, c) == (z, p, 0, 1, 1)
        rows.append((r - len(p), tuple((*key, c) for key, c in row.items())))
    assert types[-1] == (r, ())
    return rows

def endpoint(r, m, rows):
    powers = [m**j for j in range(r + 1)]
    F = []
    for h, row in rows:
        if h == 0:
            F.append([1])
            continue
        U = [[0] * (h - s + 1) for s in range(h + 1)]
        for s, i, e, c in row:
            w = c * powers[e]
            for j, v in enumerate(F[i]):
                U[s][j] += w * v
        diff = [0] * (h + 2)
        for s in range(1, h + 1):
            sign = 1 if s % 2 else -1
            for j, v in enumerate(U[s]):
                diff[j] += sign * v
                diff[j + s + 1] -= sign * v
        for j in range(1, h + 1):
            diff[j] += diff[j - 1]
        F.append(diff[:h + 1])
    H = F[-1][:]
    for s in range(1, r + 1):
        for j, v in enumerate(U[s]):
            H[j + s] += (-1)**s * v
    assert H.pop() == 0 and H == H[::-1]
    rem = H[:]
    g = []
    for j in range((r - 1)//2 + 1):
        v = rem[j]
        g.append(v)
        for i in range(r - 2*j):
            rem[i + j] -= v * comb(r - 1 - 2*j, i)
    assert not any(rem) and min(g) > 0
    return tuple(g)

def differences(rows):
    out = []
    while rows:
        out.append(rows[0])
        rows = [tuple(y - x for x, y in zip(a, b))
                for a, b in zip(rows, rows[1:])]
    return out

def ev(g, t):  # denominator^degree times g(-t)
    a, b = t.numerator, t.denominator
    return sum(v * (-a)**i * b**(len(g) - 1 - i) for i, v in enumerate(g))

grid = sorted({Fraction(i, j) for i in range(1, 18) for j in range(1, 81)}
              | {Fraction(2)**e * Fraction(16+j, 16)
                 for e in range(-20, 12) for j in range(16)})

def separators(rows):
    d = len(rows[0]) - 1
    if any(v[0] <= 0 or v[-1] <= 0 for v in rows):
        return None
    runs = []
    for t in grid:
        first = ev(rows[0], t)
        s = (first > 0) - (first < 0)
        if not s or not all(s * ev(v, t) > 0 for v in rows[1:]):
            continue
        if not runs or runs[-1][0] != s:
            runs.append((s, []))
        runs[-1][1].append(t)
    interiors = []
    for s, points in runs:
        if len(interiors) < d - 1 and s == (-1)**(1 + len(interiors)):
            interiors.append(min(points, key=lambda x: (
                max(x.numerator, x.denominator), x.numerator + x.denominator)))
    return interiors if len(interiors) == d - 1 else None

ms = [*range(2, 17), 32, 128]
for r in (7, 9, 11):
    G = {}
    newton = []
    for full in (False, True):
        rows = incidence(r, full)
        for m in ms:
            g = endpoint(r, m, rows)
            assert g[0] == prod(1 + i*m for i in range(r-1)) * (
                (r-1)*(m-1) + r*full)
            G[m, full] = g
        D = differences([G[m, full] for m in range(2, 2+r)])
        for m in ms:
            assert G[m, full] == tuple(sum(comb(m-2, i)*v[j]
                for i, v in enumerate(D)) for j in range(len(D[0])))
        newton.extend(D)
    mixtures = {}
    for m in ms:
        for k in range(r+1):
            v = tuple((r-k)*a + k*b for a, b in zip(G[m, False], G[m, True]))
            assert all(x % r == 0 for x in v)
            mixtures[m, k] = tuple(x//r for x in v)
    print("rank", r, "integer triples", len(mixtures), flush=True)
    if r == 7:
        print("m=2 checkpoints k=0,3,r:", [mixtures[2,k] for k in (0,3,r)])
    for label, rows in (("all m>=2 Newton rows", newton),
                        ("sample endpoints", list(G.values()))):
        cuts = separators(rows)
        if cuts is not None:
            minima = [min(v[0] for v in rows)]
            minima += [min((-1)**j * ev(v,t) for v in rows)
                       for j,t in enumerate(cuts,1)]
            minima += [min(v[-1] for v in rows)]
            print(label, "cuts outward from 0", [str(-t) for t in cuts],
                  "signed minima (0,cuts,leading)", minima, flush=True)
            break
    else:
        import sympy as sp
        z = sp.Symbol("z")
        for m in ms:
            cuts = separators([G[m, False], G[m, True]])
            if cuts is not None:
                print("m", m, "cuts", [str(-t) for t in cuts])
                continue
            counts = []
            for k in range(r+1):
                g = mixtures[m,k]
                P = sp.Poly.from_list(g[::-1], z).sqf_part()
                n = P.count_roots(-sp.oo, 0)
                counts.append((P.degree(), n))
                if n != P.degree():
                    H = sum(a*z**i*(1+z)**(r-1-2*i) for i,a in enumerate(g))
                    print("CANDIDATE", r,m,k, "g",g,"H",sp.expand(H),
                          "square-free Sturm",P.sturm(), flush=True)
            print("m", m, "square-free (degree,negative count)", counts)
```
