```python
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations
from math import comb, factorial, gcd
from time import monotonic
import numpy as np

start = monotonic()
N = 9
parts = (0, 1, 2, 4, 7)
pairs = ((0, 1), (0, 2), (1, 2))
perms = list(permutations(range(3)))
pmaps = [tuple(pairs.index(tuple(sorted((p[u], p[v])))) for u, v in pairs) for p in perms]

def join(a, b):
    c = a | b
    return 7 if c.bit_count() >= 2 else c

def tr(a):
    return 2 if a == 7 else int(bool(a))

def allows(o, a):
    return o & (1 << parts.index(a))

def core(k):
    V = 3 + k
    ed = [(u, v) for v in range(3, V) for u in range(3)] + list(combinations(range(3, V), 2))
    info, rows, mult, reps, lookup, oldnu = [], [], [], [], {}, []
    ids = [-1] * (1 << len(ed))
    for m in range(len(ids)):
        cc = list(range(V))
        bits = [i for i in range(len(ed)) if m >> i & 1]
        for i in bits:
            a, b = (cc[v] for v in ed[i])
            if a != b:
                cc = [a if x == b else x for x in cc]
        p = sum(1 << j for j, (a, b) in enumerate(pairs) if cc[a] == cc[b])
        u = len(bits) - V + len(set(cc))
        ns = [u + tr(p) + tr(h) - tr(join(p, h)) for h in parts]
        oldnu.append(ns)
        o = sum(1 << j for j in range(5)
                if all(oldnu[m ^ (1 << i)][j] == ns[j] - 1 for i in bits))
        if not allows(o, 7):
            continue
        hist = Counter()
        if m:
            d = (m-1) & m
            while True:
                if ids[d] >= 0:
                    hist[ids[d]] += 1
                if not d:
                    break
                d = (d-1) & m
        row = tuple(sorted(hist.items()))
        key = ns[-1], p, o, row
        if key not in lookup:
            lookup[key] = len(info)
            info.append(key[:3])
            rows.append(row)
            mult.append(0)
            reps.append(bits)
        ids[m] = lookup[key]
        mult[ids[m]] += 1
    maps = []
    for p in perms:
        emap = [1 << ed.index((p[u] if u < 3 else u, v)) for u, v in ed]
        image = np.array([ids[sum(emap[i] for i in bits)] for bits in reps])
        assert sorted(image) == list(range(len(info)))
        maps.append(image)
    return info, rows, mult, [[ed[i] for i in bits] for bits in reps], maps, ids[-1]

A, B = core(2), core(3)
na, nb = len(A[0]), len(B[0])
rotidx = [(b[:, None]*na + a[None, :]).ravel() for a, b in zip(A[4], B[4])]
allc = [tuple(z.count(j) for j in range(1, 5))
        for z in combinations_with_replacement(range(5), N)]
def canonical(c):
    return tuple(sorted(c[:3], reverse=True)) + c[3:]
cc = sorted(set(map(canonical, allc)), key=lambda c: (sum(c), c[3], c))
idx = {c: i for i, c in enumerate(cc)}
rot = {}
for c in allc:
    d = canonical(c)
    rot[c] = idx[d], next(ip for ip, pm in enumerate(pmaps)
                          if all(d[pm[i]] == c[i] for i in range(3)))

def part(c):
    p = 0
    for t, w in zip(parts[1:], c):
        if w:
            p = join(p, t)
    return p

erows, last, eind = [], [-1]*len(cc), []
for k, c in enumerate(cc):
    leaves = [i for i, m in enumerate(c) for _ in range(m)]
    rest = []
    for i in set(leaves):
        v = list(c)
        v[i] -= 1
        rest.append((parts[i+1], part(v)))
    o = sum(1 << j for j, h in enumerate(parts)
            if all((join(h, p) & t) == t for t, p in rest))
    eind.append((sum(c)+c[3], part(c), o))
    hist = Counter({(0, 0, 0, 0): 1})
    for i in leaves:
        nxt = hist.copy()
        for v, w in hist.items():
            for j in (range(4) if i == 3 else (i,)):
                d = list(v)
                d[j] += 1
                nxt[tuple(d)] += w
        hist = nxt
    assert hist.pop(c) == 1
    row = [(rot[v][0], rot[v][1], w) for v, w in hist.items()]
    for src, ip, w in row:
        assert src < k
        last[src] = k
    erows.append(row)

R, m = 12+2*N, 19+3*N
# Each coefficient in any partial subgraph sum is bounded by the number
# of edge subsets times the maximal-chain bound times the gamma-basis bound.
bits = (factorial(m)//factorial(m-R)).bit_length() + m + R + 3
X = 1 << bits
mask = X-1
XP = [X**j for j in range(R+1)]
basis = [[(X**i)*(1+X)**(r-1-2*i) for i in range((r-1)//2+1)] for r in range(R+1)]

# For a partial signed sum a of polynomials from ranks s>0,
# palindromicity means sum x^(r-s+1) f_s(x) = x^r a(1/x).
# Reverse signed base-X digits by first biasing every digit by X/2.
reversers = {}
for r in range(1, R+1):
    L = 1 << r.bit_length()
    if L not in reversers:
        pad = (X//2)*((X**L-1)//mask)
        stages = []
        j = 1
        while j < L:
            low = ((X**L-1)//(X**(2*j)-1))*(X**j-1)
            stages.append((bits*j, low))
            j *= 2
        reversers[L] = pad, stages
def solver(r):
    L = 1 << r.bit_length()
    pad, stages = reversers[L]
    shift = bits*(L-1-r)
    constant = 1-XP[r]
    def solve(a):
        u = a + pad
        for d, low in stages:
            u = ((u & low) << d) | ((u >> d) & low)
        rev = (u-pad) >> shift
        return (constant + a - rev)//mask
    return solve
solvers = [None] + [solver(r) for r in range(1, R+1)]

def gamma(h, r):
    g = []
    for i, b in enumerate(basis[r]):
        v = (h >> (bits*i)) & mask
        h -= v*b
        g.append(v)
    assert h == 0 and g[0] > 0
    return tuple(g)

def primitive(a):
    while a and not a[-1]:
        a.pop()
    if not a:
        return []
    d = gcd(*a)
    return [v//d for v in a] if d != 1 else a

def negative_rem(a, b):
    l = b[-1]
    if len(a) == len(b)+1:
        m = a[-2]*l - a[-1]*b[-2]
        u, v = a[-1]*l, l*l
        return primitive([m*b[i] + (u*b[i-1] if i else 0) - v*a[i] for i in range(len(b)-1)])
    c = a[:]
    while len(c) >= len(b):
        shift = len(c)-len(b)
        h = gcd(c[-1], l)
        u, v = abs(l)//h, (c[-1]//h)*(1 if l > 0 else -1)
        c = [u*x for x in c]
        for i, y in enumerate(b):
            c[shift+i] -= v*y
        c = primitive(c)
    return [-x for x in c]

def changes(seq):
    s = [v > 0 for v in seq if v]
    return sum(u != v for u, v in zip(s, s[1:]))

def sturm(g):
    a = primitive(list(g))
    d = len(a)-1
    if not d:
        return 0, 0
    b = primitive([i*a[i] for i in range(1, d+1)])
    chain = [a, b]
    while len(b) > 1:
        c = negative_rem(a, b)
        if not c:
            from sympy import Poly, symbols
            sq = Poly.from_list(list(reversed(g)), symbols('t')).sqf_part()
            coeff = list(map(int, reversed(sq.all_coeffs())))
            return sturm(coeff)
        a, b = b, c
        chain.append(b)
    return d, (changes([p[-1]*(-1)**(len(p)-1) for p in chain])
               - changes([p[0] for p in chain]))

from functools import lru_cache
@lru_cache(None)
def scale(d, u, v):
    return tuple(u**d-u**i*v**(d-i) for i in range(d))
def separated(g, u, v):
    a = primitive(list(g))
    d = len(a)-1
    if d < 2:
        return True
    b = primitive([x*y for x, y in zip(a, scale(d, u, v))])
    while len(b) > 1:
        c = negative_rem(a, b)
        if len(c) != len(b)-1 or c[-1] <= 0:
            return False
        a, b = b, c
    return bool(b and b[0] > 0)

def edges(k, i, j):
    leaves = [l for l, w in enumerate(cc[k]) for _ in range(w)]
    return (A[3][i]+[(u+2 if u >= 3 else u, v+2) for u, v in B[3][j]]
            + [(t, 8+h) for h, l in enumerate(leaves) for t in (range(3) if l == 3 else pairs[l])])

saved = [None]*len(cc)
seen = [set() for _ in range(R+1)]
corewt = np.outer(B[2], A[2])
histwt = []
rank_templates = {}
aones = [[s for s, w in row if w == 1] for row in A[1]]
aweighted = [[(s, w) for s, w in row if w != 1] for row in A[1]]
drops = repeated = not2 = 0
best_upper, worst = 512, None
for k, c in enumerate(cc):
    n = sum(c)
    qe, pe, oe = eind[k]
    if (pe, oe) not in rank_templates:
        t = np.full((nb, na), -1000, dtype=np.int16)
        for j, (qb, pb, ob) in enumerate(B[0]):
            for i, (qa, pa, oa) in enumerate(A[0]):
                ab = join(pa, pb)
                if allows(oa, join(pb, pe)) and allows(ob, join(pa, pe)) and allows(oe, ab):
                    t[j, i] = qa+qb-tr(join(ab, pe))
        rank_templates[pe, oe] = t
    ranks = rank_templates[pe, oe] + qe
    histwt.append(int(corewt[ranks > 0].sum()))
    ext = np.zeros(nb*na, dtype=object)
    for src, ip, w in erows[k]:
        arr = saved[src] if not ip else saved[src][rotidx[ip]]
        if w == 1:
            ext += arr
        else:
            ext += arr*w
    for src in set(s for s, ip, w in erows[k] if last[s] == k):
        saved[src] = None
    ext = ext.reshape(nb, na)
    aa = np.zeros((nb, na), dtype=object)
    yy = np.zeros_like(aa)
    intern, memo = {}, {}
    for j, rr in enumerate(ranks.tolist()):
        vb = np.zeros(na, dtype=object)
        for s, w in B[1][j]:
            if w == 1:
                vb += aa[s]
            else:
                vb += aa[s]*w
        initial = (vb + ext[j]).tolist()
        ff = []
        for i, r in enumerate(rr):
            va = sum(ff[s] for s in aones[i]) + sum(ff[s]*w for s, w in aweighted[i])
            f = 0
            if r > 0:
                a = initial[i]+va
                key = r, a
                f = memo.get(key)
                if f is None:
                    f = solvers[r](a)
                    memo[key] = f
                    h = -f if r & 1 else f
                    if h not in seen[r]:
                        seen[r].add(h)
                        g = gamma(h, r)
                        d = max(l for l, x in enumerate(g) if x)
                        sd, neg = sturm(g)
                        drops += d != len(g)-1
                        repeated += sd < d
                        if sd != neg:
                            print("DEFICIT TO RECHECK", n, r, g, sd, neg, edges(k, i, j), flush=True)
                            raise SystemExit
                        if not separated(g, 2, 1):
                            not2 += 1
                            if best_upper == 512 or not separated(g, best_upper, 256):
                                low, high = 256, best_upper
                                while high-low > 1:
                                    mid = (low+high)//2
                                    if separated(g, mid, 256):
                                        low = mid
                                    else:
                                        high = mid
                                if worst is None or high < best_upper:
                                    best_upper, worst = high, (n, r, c, edges(k, i, j))
            ff.append(f)
            aa[j, i] = f+va
            if c == (0, 0, 0, n) and i == A[-1] and j == B[-1]:
                assert r == 12+2*n
                host = gamma(f, r)
        if last[k] > k:
            row = (vb+aa[j]).tolist()
            yy[j] = [intern.setdefault(y, y) for y in row]
    if last[k] > k:
        saved[k] = yy.ravel()
    if k+1 == len(cc) or sum(cc[k+1]) != n:
        labeled = 0
        for d, wt in zip(cc[:k+1], histwt):
            l = sum(d)
            w = comb(n, l)*factorial(l)
            for q in d:
                w //= factorial(q)
            labeled += len(set(permutations(d[:3])))*w*wt
        total = sum(map(len, seen))
        if n <= 7:
            assert (labeled, total) == [(130713,547), (787635,2216), (4320755,7438),
                                        (22593071,19288), (115373947,41742),
                                        (582511183,79005), (2925430203,135962),
                                        (14655999903,217934)][n]
        print("n,labeled,rank_gamma,drops,repeats,not_mesh2,seconds",
              n, labeled, total, drops, repeated, not2, round(monotonic()-start, 2), flush=True)
        if worst:
            print("minimum mesh in (lo/256,hi/256]", best_upper-1, best_upper,
                  "witness n,rank,counts,edges", worst, flush=True)
        if n >= 8:
            print("full_host_gamma", n, host, flush=True)
```
