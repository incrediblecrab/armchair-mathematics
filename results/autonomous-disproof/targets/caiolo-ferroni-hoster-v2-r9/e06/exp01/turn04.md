```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations
from math import comb, factorial, gcd
from time import monotonic
import numpy as np

N = 7
start = monotonic()
parts = (0, 1, 2, 4, 7)
pairs = ((0, 1), (0, 2), (1, 2))
perms = list(permutations(range(3)))
pair_maps = [tuple(pairs.index(tuple(sorted((p[u], p[v])))) for u, v in pairs)
             for p in perms]

def join(a, b):
    c = a | b
    return 7 if c.bit_count() >= 2 else c

def tr(a):
    return 2 if a == 7 else int(bool(a))

def allows(o, a):
    return o & (1 << parts.index(a))

def core(k):
    V = 3 + k
    ed = [(i, j) for j in range(3, V) for i in range(3)] + list(combinations(range(3, V), 2))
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
            d = (m - 1) & m
            while True:
                if ids[d] >= 0:
                    hist[ids[d]] += 1
                if not d:
                    break
                d = (d - 1) & m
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
allc = [tuple(a.count(j) for j in range(1, 5))
        for a in combinations_with_replacement(range(5), N)]
def canonical(c):
    return tuple(sorted(c[:3], reverse=True)) + c[3:]
cc = sorted(set(map(canonical, allc)), key=lambda c: (2*sum(c) + c[3], c))
idx = {c: i for i, c in enumerate(cc)}
rot = {}
for c in allc:
    d = canonical(c)
    rot[c] = idx[d], next(ip for ip, pm in enumerate(pair_maps)
                          if all(d[pm[i]] == c[i] for i in range(3)))

def part(c):
    p = 0
    for t, k in zip(parts[1:], c):
        if k:
            p = join(p, t)
    return p

E = []
emit = [[[] for _ in perms] for c in cc]
for k, c in enumerate(cc):
    leaves = [i for i, m in enumerate(c) for _ in range(m)]
    rest = []
    for i in set(leaves):
        d = list(c)
        d[i] -= 1
        rest.append((parts[i+1], part(d)))
    o = sum(1 << j for j, h in enumerate(parts)
            if all((join(h, p) & t) == t for t, p in rest))
    E.append((sum(c) + c[3], part(c), o))
    hist = Counter({(0, 0, 0, 0): 1})
    for i in leaves:
        nxt = hist.copy()
        for d, w in hist.items():
            for j in (range(4) if i == 3 else (i,)):
                v = list(d)
                v[j] += 1
                nxt[tuple(v)] += w
        hist = nxt
    assert hist.pop(c) == 1
    for d, w in hist.items():
        src, ip = rot[d]
        assert src < k
        emit[src][ip].append((k, w))

shape = len(E), len(A[0]), len(B[0])
rotidx = [(a[:, None]*shape[2] + b[None, :]).ravel() for a, b in zip(A[4], B[4])]
assert np.array_equal(rotidx[0], np.arange(shape[1]*shape[2]))
rk = np.full(shape, -1, dtype=np.int16)
templates = {}
for k, (qe, pe, oe) in enumerate(E):
    if (pe, oe) not in templates:
        t = np.full(shape[1:], -1000, dtype=np.int16)
        for i, (qa, pa, oa) in enumerate(A[0]):
            for j, (qb, pb, ob) in enumerate(B[0]):
                ab = join(pa, pb)
                if allows(oa, join(pb, pe)) and allows(ob, join(pa, pe)) and allows(oe, ab):
                    t[i, j] = qa + qb - tr(join(ab, pe))
        templates[pe, oe] = t
    t = templates[pe, oe] + qe
    rk[k] = np.where(t >= 0, t, -1)
R = 12 + 2*N
assert rk.max() == R and np.count_nonzero(rk == 0) == 1
ids = [np.flatnonzero(rk.ravel() == r) for r in range(R+1)]
present = [set(map(int, np.unique(v))) for v in rk]
bits = (factorial(19+3*N)//factorial(19+3*N-R)).bit_length() + 1
T = 1 << bits
Q = [1, 1]
for r in range(2, R+1):
    Q.append(Q[-1] - T*Q[-2])
H = np.zeros(shape, dtype=object)
hf = H.ravel()
for r in range(1, R+1):
    hf[ids[r]] = (-1)**(r+1)*Q[r-1]

def core_zeta(z, axis, rows):
    b = np.moveaxis(z, axis, 0)
    for i in reversed(range(len(rows))):
        for j, w in rows[i]:
            if w == 1:
                b[i] += b[j]
            else:
                b[i] += b[j]*w

for s in range(1, R):
    z = np.zeros(shape, dtype=object)
    z.ravel()[ids[s]] = hf[ids[s]]
    core_zeta(z, 1, A[1])
    core_zeta(z, 2, B[1])
    v = z.reshape(shape[0], -1)
    for d in reversed(range(len(cc))):
        if s not in present[d]:
            continue
        for ip, targets in enumerate(emit[d]):
            if not targets:
                continue
            arr = v[d] if not ip else v[d, rotidx[ip]]
            for k, w in targets:
                if w == 1:
                    v[k] += arr
                else:
                    v[k] += arr*w
    for r in range(s+1, R+1):
        hf[ids[r]] -= ((-1)**(r-s)*Q[r-s])*z.ravel()[ids[r]]
    del v, z
print("DP seconds", round(monotonic()-start, 2), "shape", shape, flush=True)

def unpack(v, r):
    d = (r-1)//2
    assert v > 0 and v.bit_length() <= bits*(d+1)
    return tuple((v >> (bits*i)) & (T-1) for i in range(d+1))

def prim(a):
    while a and not a[-1]:
        a.pop()
    if not a:
        return []
    h = gcd(*a)
    return [v//h for v in a] if h != 1 else a

def negative_rem(a, b):
    l = b[-1]
    if len(a) == len(b)+1:
        # Multiply the exact negative remainder by the positive square l^2.
        m = a[-2]*l - a[-1]*b[-2]
        u, v = a[-1]*l, l*l
        c = [m*b[i] + (u*b[i-1] if i else 0) - v*a[i] for i in range(len(b)-1)]
        return prim(c)
    c = a[:]
    while len(c) >= len(b):
        shift = len(c)-len(b)
        h = gcd(c[-1], l)
        u, v = abs(l)//h, (c[-1]//h)*(1 if l > 0 else -1)
        c = [u*x for x in c]
        for i, y in enumerate(b):
            c[shift+i] -= v*y
        c = prim(c)
    return [-x for x in c]

def changes(seq):
    s = [v > 0 for v in seq if v]
    return sum(u != v for u, v in zip(s, s[1:]))

def sturm(g):
    a = prim(list(g))
    d = len(a)-1
    assert a[0] > 0
    if not d:
        return 0, 0
    b = prim([i*a[i] for i in range(1, d+1)])
    chain = [a, b]
    while len(b) > 1:
        c = negative_rem(a, b)
        if not c:
            from sympy import Poly, symbols
            sq = Poly.from_list(a0 := list(reversed(g)), symbols('t')).sqf_part()
            coeff = list(map(int, reversed(sq.all_coeffs())))
            return sturm(coeff if coeff[0] > 0 else [-v for v in coeff])
        a, b = b, c
        chain.append(b)
    return d, (changes([p[-1]*(-1)**(len(p)-1) for p in chain])
               - changes([p[0] for p in chain]))

@lru_cache(None)
def scale_coeff(d, u, v):
    return tuple(u**d-u**i*v**(d-i) for i in range(d))

def separated(g, u, v):
    # For f with simple negative zeros, strict interlacing of f and
    # u^d*f(t)-v^d*f(u*t/v) is equivalent to adjacent root ratios > u/v.
    a = prim(list(g))
    d = len(a)-1
    if d < 2:
        return True
    b = prim([x*y for x, y in zip(a, scale_coeff(d, u, v))])
    while len(b) > 1:
        c = negative_rem(a, b)
        if len(c) != len(b)-1 or c[-1] <= 0:
            return False
        a, b = b, c
    return bool(b and b[0] > 0)

core_weight = np.outer(A[2], B[2]).astype(np.int64)
weight_per_hist = [int(core_weight[t > 0].sum()) for t in rk]
seen = [set() for _ in range(R+1)]
repeated = drops = not2 = not15 = 0
for n in range(N+1):
    histids = [k for k, c in enumerate(cc) if sum(c) == n]
    labeled = 0
    for k, c in enumerate(cc):
        l = sum(c)
        if l > n:
            continue
        w = comb(n, l)*factorial(l)
        for q in c:
            w //= factorial(q)
        labeled += len(set(permutations(c[:3])))*w*weight_per_hist[k]
    for r in range(1, 13+2*n):
        vals = set()
        for k in histids:
            if r in present[k]:
                vals.update(H[k][rk[k] == r])
        vals.difference_update(seen[r])
        seen[r].update(vals)
        for v in vals:
            g = unpack(v, r)
            d = max(i for i, x in enumerate(g) if x)
            sd, neg = sturm(g)
            repeated += sd < d
            drops += d != len(g)-1
            if sd != neg:
                for k in histids:
                    loc = np.argwhere((rk[k] == r) & (H[k] == v))
                    if len(loc):
                        i, j = loc[0]
                        ed = A[3][i] + [(a+2 if a >= 3 else a, b+2) for a, b in B[3][j]]
                        leaves = [l for l, q in enumerate(cc[k]) for _ in range(q)]
                        ed += [(t, 8+h) for h, l in enumerate(leaves)
                               for t in (range(3) if l == 3 else pairs[l])]
                        print("DEFICIT TO RECHECK", n, r, g, sd, neg, ed, flush=True)
                        raise SystemExit
            if not separated(g, 2, 1):
                not2 += 1
                not15 += not separated(g, 3, 2)
    total = sum(map(len, seen))
    if n <= 5:
        assert (labeled, total) == [(130713,547), (787635,2216), (4320755,7438),
                                    (22593071,19288), (115373947,41742),
                                    (582511183,79005)][n]
    host = unpack(H[idx[0,0,0,n], A[-1], B[-1]], 12+2*n)
    print("n,labeled,rank_gamma,drops,repeats,not_mesh2,not_mesh3/2",
          n, labeled, total, drops, repeated, not2, not15,
          "seconds", round(monotonic()-start, 2), flush=True)
    if n >= 6:
        print("full_host_gamma", n, host, flush=True)
```
