```python
from itertools import product
from math import comb, factorial, prod
from collections import Counter, defaultdict
from time import monotonic

start = monotonic()
edges = [(1 << i) | (1 << ((i + 1) % 5)) for i in range(5)]
cuts = [(T.bit_count(), [i for i, e in enumerate(edges) if e & ~T])
        for T in range(32)]
rank2 = {a: min(k + sum(a[i] for i in I) for k, I in cuts)
         for a in product(range(3), repeat=5)}

def rank(a):
    return rank2[tuple(min(v, 2) for v in a)]

types = {}
for a in product(range(4), repeat=5):
    r = rank(a)
    cyclic = all(rank(a[:i] + (v - 1,) + a[i+1:]) == r
                 for i, v in enumerate(a) if v)
    types[a] = (r, cyclic)

def orbit(a):
    return {t[i:] + t[:i] for t in (a, a[::-1]) for i in range(5)}

def key(a):
    return min(orbit(a))

cube = {key(a) for a in product(range(3, 9), repeat=5)}
assert sum(len(orbit(a)) for a in cube) == 6**5
U = 24
adj = {(u, v, 3, 3, 3) for u in range(3, U+1) for v in range(u, U+1)}
dis = {(u, 3, v, 3, 3) for u in range(3, U+1) for v in range(u, U+1)}
rows = {}

def compute_box(caps, targets):
    dims = tuple(v+1 for v in caps)
    steps = [prod(dims[i+1:]) for i in range(5)]
    nmax = sum(caps)
    # A maximal flag injects into an ordered list of distinct element labels.
    # Thus 2^n n! bounds each H coefficient and 4^n n! bounds each transform digit.
    bits = factorial(nmax).bit_length() + 2*nmax + 3
    base = 1 << bits
    mask, half = base-1, base//2
    table = [[0]*prod(dims) for _ in range(5)]
    stencil = [[[(j*steps[i], comb(v, j)) for j in range(1, v+1)]
                for v in range(dims[i])] for i in range(5)]
    cyc_count = 0
    for idx, a in enumerate(product(*(range(v) for v in dims))):
        inc = [sum(w*table[i][idx-off] for off,w in stencil[i][a[i]])
               for i in range(5)]
        r, cyclic = types[tuple(min(3, v) for v in a)]
        hpack = 0
        if idx and cyclic:
            cyc_count += 1
            q = sum(a)-r
            # Proper, nonempty cyclic restrictions only; h_c=(-1)^q(c) H_c.
            t = sum(inc)
            coeff = []
            for _ in range(q+1):
                v = t & mask
                if v >= half:
                    v -= base
                coeff.append(v)
                t = (t-v) >> bits
            assert not t and coeff[q-1:] == [0, 0]
            # (1-x) h_a = x^q-1 - T(x) + x^q T(1/x).
            low, acc = [], -1
            L = q-1
            for j in range(L//2+1):
                acc += coeff[q-j] - coeff[j]
                low.append(acc)
            h = low + (low[::-1] if L % 2 else low[-2::-1])
            assert len(h) == q
            for c in reversed(h):
                hpack = (hpack << bits) + c
            if a in targets:
                g = []
                for j, c in enumerate(low):
                    g.append(((-1)**q)*c -
                             sum(v*comb(L-2*i, j-i) for i,v in enumerate(g)))
                while len(g) > 1 and not g[-1]:
                    g.pop()
                k = key(a)
                if k in rows:
                    assert rows[k] == tuple(g)
                rows[k] = tuple(g)
        for i in range(5):
            table[i][idx] = hpack
            hpack += inc[i]
    print("box", caps, "nonempty cyclic occupancies", cyc_count,
          "cumulative target orbits", len(rows), "seconds", round(monotonic()-start, 2),
          flush=True)

compute_box((8,)*5, cube)
compute_box((U,U,3,3,3), adj)
compute_box((U,3,U,3,3), dis)
assert set(rows) == cube | {key(a) for a in adj | dis}

def sign_at(g, p, k):
    # sign of Gamma(-p/2^k), with positive denominator cleared.
    v = g[-1]
    shift = 0
    for c in reversed(g[:-1]):
        shift += k
        v = (c << shift) - p*v
    return (v > 0) - (v < 0)

def separators(gs, n, subdivisions):
    d = len(gs[0])-1
    if not all(g[0] > 0 and g[-1] > 0 for g in gs):
        return None
    wanted, pts = -1, []
    if d <= 1:
        return pts
    for e in range(-n-6, n+7):
        for j in range(subdivisions, 2*subdivisions):
            exp = e - (subdivisions.bit_length()-1)
            p, k = j << max(exp, 0), max(-exp, 0)
            if all(sign_at(g, p, k) == wanted for g in gs):
                pts.append((p,k))
                wanted = -wanted
                if len(pts) == d-1:
                    return pts
    return None

groups = defaultdict(list)
for a, g in rows.items():
    groups[sum(a), len(g)-1].append((a,g))

failed, common, methods, degree_loss = [], {}, Counter(), []
for (n, d), pairs in sorted(groups.items()):
    gs = [g for a,g in pairs]
    pts = separators(gs, n, 4)
    if pts is None:
        pts = separators(gs, n, 16)
    if pts is not None:
        common[n,d] = pts
        methods["common strict sign certificate"] += len(gs)
    for a,g in pairs:
        if d != (n-6)//2:
            degree_loss.append((a,d))
        if pts is not None:
            continue
        if separators([g], n, 16) is not None:
            methods["individual strict sign certificate"] += 1
            continue
        from sympy import Poly, symbols, Rational
        z = symbols("z")
        f = Poly.from_list(list(reversed(g)), z)
        neg = sum(m for fac,m in f.sqf_list()[1]
                  for interval in fac.intervals(sup=0)
                  if interval[0] != (0,0))
        methods["exact squarefree isolation"] += 1
        if neg != d:
            failed.append((a, g, neg, d))
print("root certificates", dict(methods), "common groups", len(common), "/", len(groups))
print("deficits", failed[:5], "degree losses", degree_loss[:5], flush=True)

relations = Counter()
for u in range(4,U+1):
    for v in range(u,U+1):
        ga, gd = (rows[key(a)] for a in ((u,v,3,3,3),(u,3,v,3,3)))
        signs = {(x>y)-(x<y) for x,y in zip(ga,gd,strict=True)}
        relations[tuple(sorted(signs))] += 1
print("adjacent minus disjoint: coefficient sign sets", dict(relations))
print("orbit counts: cube, adjacent, disjoint, union",
      len(cube), len(adj), len(dis), len(rows))
for a in ((3,)*5, (4,4,3,3,3), (4,3,4,3,3), (8,)*5, (24,24,3,3,3), (24,3,24,3,3)):
    g = rows[key(a)]
    print("a", a, "degree", len(g)-1, "Gamma ascending",
          g if sum(a) <= 17 else (g[0], "...", g[-1]))
for n in (15, 17, 40, 57):
    k = (n,(n-6)//2)
    if k in common:
        print("n", n, "common interior separators t=p/2^k, increasing", common[k])
print("seconds", round(monotonic()-start, 2))
```
