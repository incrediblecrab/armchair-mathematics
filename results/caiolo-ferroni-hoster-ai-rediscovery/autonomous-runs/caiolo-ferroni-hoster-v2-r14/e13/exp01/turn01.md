```python
from collections import Counter, defaultdict
from functools import cache
from itertools import accumulate, combinations, product
from math import comb, gcd
import sympy as sp

@cache
def B(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def canonical(p, R, C, D):
    keys = []
    for A, T, U in ((R, C, D), (C, R, tuple((j, i) for i, j in D))):
        if len(A) < len(T):
            continue
        maps = ([(a, A[0]) for a in range(1, p)] if len(A) == 1 else
                [(pow(v-u, -1, p), u) for u, v in (A, A[::-1])])
        for a, u in maps:
            def g(i):
                return a*(i-u) % p
            keys.append((tuple(sorted(map(g, A))), tuple(sorted(map(g, T))),
                         tuple(sorted((g(i), g(j)) for i, j in U))))
    return min(keys)

@cache
def geometry(p):
    pts = [(i, j, i*j % p) for i, j in product(range(p), repeat=2)]
    planes = set()
    for pivot in range(4):
        for tail in product(range(p), repeat=3-pivot):
            a, b, c, d = (0,)*pivot + (1,) + tail
            mask = sum(1 << e for e, (i, j, ij) in enumerate(pts)
                       if (a+b*i+c*j+d*ij) % p == 0)
            if mask.bit_count() >= 4:
                planes.add(mask)
    lines = set()
    for P, Q in combinations(pts, 2):
        direction = tuple(v-u for u, v in zip(P, Q))
        mask = 0
        for t in range(p):
            i, j, h = ((u+t*v) % p for u, v in zip(P, direction))
            if i*j % p == h:
                mask |= 1 << (i*p+j)
        if mask.bit_count() >= 3:
            lines.add(mask)
    return lines, planes

def profile(p, key):
    R, C, D = key
    E = sum(1 << (i*p+j) for i, j in product(range(p), repeat=2)
            if (i in R or j in C or i == j) and (i, j) not in D)
    n = E.bit_count()
    gl, gp = geometry(p)
    lines = {m & E for m in gl if (m & E).bit_count() >= 3}
    cuts = {m & E for m in gp if (m & E).bit_count() >= 4}
    assert max(map(int.bit_count, cuts)) <= n-2  # rank four, no coloop
    planes = [m for m in cuts if not any(m & l == m for l in lines)]
    return (n, tuple(sorted(l.bit_count() for l in lines)),
            tuple(sorted((m.bit_count(), tuple(sorted(l.bit_count() for l in lines
                                                       if l & m == l))) for m in planes)))

# h_F[k] sums H*_{(N|A)*} over cyclic k-sets A spanning F.
# Extend the cyclic recurrence to noncyclic A by assigning them zero:
# the cyclic subsets are exactly those of their cyclic core, of the same nullity.
@cache
def summed(s, f, lines, planes):
    lc, pc = Counter(lines), Counter(planes)
    incid = defaultdict(Counter)
    for (v, ls), m in pc.items():
        for l, num in Counter(ls).items():
            incid[l][v] += m*num
    line_h = {l: summed(2, l, (), ()) for l in lc}
    plane_h = {P: summed(3, P[0], P[1], ()) for P in pc}
    h = [()]*(f+1)
    for k in range(s+1, f+1):
        q = k-s
        spanning = B(f, k) - sum(m*B(l, k) for l, m in lc.items())
        spanning -= sum(m*(B(v, k)-sum(B(l, k) for l in ls))
                        for (v, ls), m in pc.items())
        assert spanning >= 0
        diff = [(-1)**(q+1)*spanning] + [0]*q

        def add(coeff, d, multiplicity):
            assert multiplicity >= 0
            if not multiplicity:
                return
            assert d >= 0
            w = multiplicity if d % 2 else -multiplicity
            for i, a in enumerate(coeff):
                diff[i] += w*a
                diff[i+d+1] -= w*a

        for j in range(s+1, k):
            add(h[j], k-j, B(f-j, k-j))
        for l, m in lc.items():
            for j in range(3, min(l, k-1)+1):
                inside = B(l-j, k-j)
                ways = m*(B(f-j, k-j)-inside)
                ways -= sum(num*(B(v-j, k-j)-inside) for v, num in incid[l].items())
                add(line_h[l][j], q-(j-2), ways)
        for P, m in pc.items():
            v = P[0]
            for j in range(4, min(v, k-1)+1):
                ways = m*(B(f-j, k-j)-B(v-j, k-j))
                add(plane_h[P][j], q-(j-3), ways)
        h[k] = tuple(accumulate(diff[:-1]))
        assert h[k] == h[k][::-1] and min(h[k]) >= 0
    return tuple(h)

def gamma(h):
    L = len(h)-1
    g = []
    for j in range(L//2+1):
        g.append(h[j]-sum(a*B(L-2*i, j-i) for i, a in enumerate(g)))
    assert all(h[j] == sum(a*B(L-2*i, j-i) for i, a in enumerate(g))
               for j in range(L+1))
    return tuple(g)

def primitive(a):
    i = 0
    while i < len(a) and not a[i]:
        i += 1
    a = a[i:]
    if not a:
        return []
    c = gcd(*a)
    return [v//c for v in a]

def variations(a):
    signs = [v > 0 for v in a if v]
    return sum(u != v for u, v in zip(signs, signs[1:]))

def sturm_ends(a):
    a = primitive(a)
    b = primitive([v*(len(a)-1-i) for i, v in enumerate(a[:-1])])
    seq = [a]
    while b:
        seq.append(b)
        r = a
        while len(r) >= len(b):
            m, t = abs(b[0]), r[0] * (1 if b[0] > 0 else -1)
            r = primitive([m*v - (t*b[i] if i < len(b) else 0)
                           for i, v in enumerate(r)])
        a, b = b, [-v for v in r]
    return (variations([(-1)**(len(v)-1)*v[0] for v in seq]),
            variations([v[-1] for v in seq]))

z = sp.Symbol("z")
@cache
def certificate(g):
    P = sp.Poly.from_list(g[::-1], z, domain=sp.ZZ)
    _, factors = P.sqf_list()
    out = []
    for F, e in factors:
        left, right = sturm_ends(list(map(int, F.all_coeffs())))
        out.append((F.degree(), e, left, right))
    return tuple(out)

for p in (5, 7):
    choices = [(i,) for i in range(p)] + list(combinations(range(p), 2))
    weight = Counter()
    for R, C in product(choices, repeat=2):
        crosses = tuple(product(R, C))
        for k in range(len(crosses)+1):
            for D in combinations(crosses, k):
                # Translating j by -1 identifies the shifted graph with the diagonal.
                weight[canonical(p, R, C, D)] += 2
    gammas, hist, certs = {}, defaultdict(list), Counter()
    hits = 0
    for key in sorted(weight):
        n, ls, ps = profile(p, key)
        h = summed(4, n, ls, ps)[n]
        g = gamma(h)
        cert = certificate(g)
        roots = sum(e*(a-b) for _, e, a, b in cert)
        if roots != (len(g)-1) or g[0] <= 0 or g[-1] <= 0:
            hits += 1
            print("DEFICIT", p, key, n, "H", h, "Gamma", g, "Sturm", cert, flush=True)
        gammas[key] = g
        hist[n].append((weight[key], g))
        certs[cert] += 1
    print("FIELD", p, "affine/swap orbits", len(weight), "labelled parameter choices",
          sum(weight.values()), "distinct Gamma", len(set(gammas.values())), "hits", hits)
    print("n: (orbit count, labelled count, distinct Gamma)",
          {n: (len(v), sum(w for w, _ in v), len({g for _, g in v}))
           for n, v in sorted(hist.items())})
    print("squarefree factor records (degree, multiplicity, V(-inf), V(0)): orbit counts",
          dict(sorted(certs.items())))

    # Matched deletions: same retained support before deletion, then remove
    # one remaining diagonal crossing versus one remaining off-diagonal crossing.
    trends = Counter()
    for R, C, D in weight:
        remaining = set(product(R, C)) - set(D)
        for u, v in product(sorted(t for t in remaining if t[0] == t[1]),
                            sorted(t for t in remaining if t[0] != t[1])):
            a = gammas[canonical(p, R, C, D+(u,))]
            b = gammas[canonical(p, R, C, D+(v,))]
            trend = ("equal" if a == b else "on>=off" if all(x >= y for x,y in zip(a,b))
                     else "on<=off" if all(x <= y for x,y in zip(a,b)) else "mixed")
            trends[trend] += 1
    print("matched deletion comparisons (one representative per parent orbit)", dict(trends))
    for D in (((0,0),), ((0,1),)):
        key = canonical(p, (0,1), (0,1), D)
        print("R=C={0,1}, graph j=i, deleted", D, "Gamma ascending", gammas[key],
              "certificate", certificate(gammas[key]))
    print(flush=True)
```
