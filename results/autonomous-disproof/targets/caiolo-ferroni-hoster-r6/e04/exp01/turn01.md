```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from math import prod
import numpy as np

D = 12
R = D + 4
# Every flag count is bounded by the number of complete ambient flags.
# By the descent-set interpretation, so is each gamma coefficient.
bits = R * (R + 1) // 2 + 1
B = 1 << bits
P = [1, 1]
for e in range(2, R + 1):
    P.append(P[-1] - B * P[-2])

def mask(vs):
    return sum(1 << (v - 1) for v in vs)

def points(m):
    while m:
        b = m & -m
        yield b.bit_length()
        m ^= b

def dim(w):
    return (w.bit_count() + 1).bit_length() - 1

def linear_maps(q, a=(0,)):
    if len(a) == 1 << q:
        yield a
    else:
        for v in range(1, 1 << q):
            if v not in a:
                yield from linear_maps(q, a + tuple(v ^ w for w in a))

def lut(rows, order):
    tab = np.zeros((1 << len(rows), order), dtype=np.uint16)
    for j, row in enumerate(rows):
        tab[1 << j:2 << j] = tab[:1 << j] | row
    return tab

span, subs, coords, ids = [], [], [], []
types, orbit = [], []
for q in range(5):
    m = (1 << q) - 1
    full = (1 << m) - 1
    sp = [0] * (full + 1)
    for a in range(1, full + 1):
        b = a & -a
        w = sp[a ^ b]
        sp[a] = w if w & b else w | b | mask(b.bit_length() ^ v for v in points(w))
    span.append(sp)
    spaces = sorted(set(sp))
    subs.append({w: [u for u in spaces if u & ~w == 0] for w in spaces})
    coord = {}
    for w in spaces:
        a = (0,)
        for v in points(w):
            if v not in a:
                a += tuple(v ^ z for z in a)
        tab = {0: 0}
        for j, v in enumerate(a[1:]):
            tab.update({s | (1 << (v - 1)): t | (1 << j) for s, t in tab.items()})
        coord[w] = tab
    coords.append(coord)

    group = list(linear_maps(q))
    rows = np.array([[1 << (v - 1) for v in g[1:]] for g in group],
                    dtype=np.uint16).T
    split = m // 2
    low, high = lut(rows[:split], len(group)), lut(rows[split:], len(group))
    def images(a):
        return low[a & ((1 << split) - 1)] | high[a >> split]

    seen_s, lookup = set(), {}
    for s in range(full + 1):
        if s in seen_s:
            continue
        simg = images(s)
        so = np.unique(simg)
        seen_s.update(map(int, so))
        stab = np.flatnonzero(simg == s)
        seen_t = set()
        t = full ^ s
        while True:
            if t not in seen_t and sp[s | t] == full:
                timg = images(t)
                to = np.unique(timg[stab])
                seen_t.update(map(int, to))
                c = len(types)
                types.append((q, s, t))
                orbit.append(len(so) * len(to))
                if q < 4:
                    for a, b in zip(simg.tolist(), timg.tolist()):
                        lookup[a, b] = c
                else:
                    # In dimension four, a child with full projection keeps its parent's S.
                    for b in to.tolist():
                        lookup[s, b] = c
            if t == 0:
                break
            t = (t - 1) & (full ^ s)
    ids.append(lookup)

mixed = [c for c, (q, s, t) in enumerate(types) if q == 4 and s and t]
labeled = sum((1 << a.bit_count()) - 2 for a, w in enumerate(span[4]) if w == 32767)
assert sum(orbit[c] for c in mixed) == labeled
print("mixed spanning GL-orbits:", len(mixed), "labeled colorings:", labeled, flush=True)

G = [[0] * (D + 1) for _ in range(D + 1)]
G[0][0] = 1
for h in range(1, D + 1):
    G[h][0] = 1
    for i in range(1, h + 1):
        G[h][i] = G[h-1][i-1] + (G[h-1][i] << i)
inj = [[prod((1 << n) - (1 << j) for j in range(k)) for k in range(5)]
       for n in range(D + 1)]

# In a flat of type (h,W,J), take a section of W with zero D-coordinate
# on J. Its restriction is then a standard mixed coloring on W:
# wide S intersect W and thin T intersect J. Thus only standard parents
# (J=W) are needed in the inversion; the independent flag check below
# instead keeps the original J throughout.
edges = []
for q, s, t in types:
    full = (1 << ((1 << q) - 1)) - 1
    groups = defaultdict(Counter)
    for w in subs[q][full]:
        u = dim(w)
        coord = coords[q][w]
        sw = coord[s & w]
        for j in subs[q][w]:
            tj = coord[t & j]
            if span[u][sw | tj] == (1 << ((1 << u) - 1)) - 1:
                groups[u, u - dim(j)][ids[u][sw, tj]] += 1
    edges.append([(u, k, tuple(sorted(cnt.items()))) for (u, k), cnt in groups.items()])

F = [[0] * len(types) for _ in range(D + 1)]
@cache
def aggregate(i, children):
    return sum(mult * F[i][child] for child, mult in children)

def unpack(a, k):
    assert a >= 0
    g = []
    for _ in range(k + 1):
        g.append(a & (B - 1))
        a >>= bits
    assert a == 0 and g[0] > 0
    while g[-1] == 0:
        g.pop()
    return tuple(g)

# Direct complementary flags on the original (h,W,J) types, independent
# of the orbit reduction, lower-interval standardization, and inversion.
def flag_gamma(d, s, t):
    full = 32767
    r = d + 4
    bytewidth = (r * (r + 1) // 2 + 7) // 8
    stride = 8 * bytewidth
    @cache
    def flags(h, w, j):
        rank = h + dim(w)
        ans = 1
        for u in subs[4][w]:
            a = u & j
            du, da = dim(u), dim(a)
            for jp in subs[4][a]:
                if span[4][(s & u) | (t & jp)] != u:
                    continue
                k = da - dim(jp)
                imax = h - k if s & u else min(0, h - k)
                for i in range(imax + 1):
                    rr = i + du
                    if not 0 < rr < rank:
                        continue
                    weight = (G[h][i] * inj[h-i][k]) << ((h-i) * (du-da))
                    ans += (weight * flags(i, u, jp)) << (stride * (1 << (rr-1)))
        return ans
    N = 1 << (r-1)
    raw = flags(d, full, full).to_bytes(bytewidth * N, "little")
    flags.cache_clear()
    beta = [int.from_bytes(raw[i:i+bytewidth], "little")
            for i in range(0, len(raw), bytewidth)]
    for j in range(r-1):
        b = 1 << j
        for a in range(N):
            if a & b:
                beta[a] -= beta[a ^ b]
    g = [0] * ((r-1)//2 + 1)
    for a in range(N//2):
        if not (a & (a << 1)):
            g[a.bit_count()] += beta[(N-1) ^ a]
    while g[-1] == 0:
        g.pop()
    return tuple(g)

def sign_at(g, t):
    a, b = t.numerator, t.denominator
    v, scale = g[-1], 1
    for c in reversed(g[:-1]):
        scale *= b
        v = v * a + c * scale
    return (v > 0) - (v < 0)

def certified(g, nodes):
    k = len(g) - 1
    return (len(nodes) == k-1 and g[0] > 0 and g[-1] > 0
            and all(a < b for a, b in zip(nodes, nodes[1:]))
            and all(t < 0 and sign_at(g, t) == (-1)**(k-1-j)
                    for j, t in enumerate(nodes)))

def between(lo, hi):
    # Floating point only proposes a rational; its sign is checked over Z.
    for den in range(1, 1001):
        num = int(np.floor(lo * den)) + 1
        if num < hi * den:
            return Fraction(num, den)
    return Fraction(float((lo + hi) / 2))

def separators(rows):
    roots = np.array([sorted(np.roots(np.array(g[::-1], dtype=float)).real)
                      for _, g in rows])
    nodes = []
    for j in range(roots.shape[1] - 1):
        lo, hi = max(roots[:, j]), min(roots[:, j+1])
        if lo >= hi:
            lo, hi = roots[0, j:j+2]
        nodes.append(between(lo, hi))
    return nodes

def sturm(g):
    import sympy as sy
    z = sy.Symbol("z")
    p = sy.Poly.from_list(list(reversed(g)), z, domain=sy.ZZ).sqf_part()
    assert p.eval(0) != 0
    return p.degree(), int(p.count_roots(-sy.oo, 0))

sample_s, sample_t = mask([1, 2, 3, 4]), mask([5, 8, 9, 10, 12, 15])
sample = ids[4][sample_s, sample_t]
tested = 0
for h in range(D + 1):
    by_degree = defaultdict(list)
    for c, (q, s, t) in enumerate(types):
        r = h + q
        if h and not s:
            continue
        if r == 0:
            F[h][c] = 1
            continue
        weights = [0] * (r + 1)
        for u, k, children in edges[c]:
            for i in range(h - k + 1):
                e = r - i - u
                if e:
                    weights[e] += G[h][i] * inj[h-i][k] * aggregate(i, children)
        # K^{-1}K=1, H*=K^{-1}V. The normalized [e+1]_x has
        # gamma polynomial P_e, where P_e=P_{e-1}-t P_{e-2}.
        for e in range(2, r + 1, 2):
            weights[e] = -weights[e]
        F[h][c] = sum(weights[e] * P[e] for e in range(1, r + 1))
        if h >= 5 and q == 4 and s and t:
            g = unpack(sum(weights[e] * P[e-1] for e in range(1, r + 1)), (r-1)//2)
            by_degree[len(g)-1].append((c, g))
            if c == sample and h in (5, 12):
                if h == 5:
                    assert g == flag_gamma(h, sample_s, sample_t)
                print("sample S,T,d:", list(points(sample_s)), list(points(sample_t)), h,
                      "ascending Gamma:", g, flush=True)
    if h < 5:
        continue
    assert sum(map(len, by_degree.values())) == len(mixed)
    for k, rows in sorted(by_degree.items()):
        nodes = separators(rows)
        if h == 5 and k == 4:
            old = list(map(Fraction, ("-2", "-1/2", "-1/5")))
            nold = sum(certified(g, old) for _, g in rows)
            print("d=5 previous separators certify", nold, "of", len(rows), flush=True)
            if nold == len(rows):
                nodes = old
        counts = Counter()
        for c, g in rows:
            if certified(g, nodes):
                counts["separated"] += 1
            else:
                deg, neg = sturm(g)
                counts["Sturm", deg, neg] += 1
                if neg < deg:
                    _, s, t = types[c]
                    check = flag_gamma(h, s, t)
                    assert check == g and check[0] != 0
                    print("COUNTEREXAMPLE S,T,d:", list(points(s)), list(points(t)), h,
                          "Gamma kernel = complementary flags:", g,
                          "square-free degree, distinct negative roots:", deg, neg, flush=True)
                    raise SystemExit
        tested += len(rows)
        print("d,degree:", h, k, "interior nodes:", list(map(str, nodes)),
              "exact certificates:", dict(counts), flush=True)
assert tested == 8 * len(mixed)
print("Completed orbit/parameter cases:", tested, "labeled/parameter cases:", 8*labeled)
```
