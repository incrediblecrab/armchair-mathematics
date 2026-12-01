```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations
from math import comb, factorial, gcd
from time import monotonic
import numpy as np

# Exhaust a rank range for ALL n, rather than choosing another host cutoff.
# Identifying the three terminals increases nullity by at most two.
# In the identified graph each active pair contributes 1, each triple 2.
CAP = 18
L = CAP + 2
start = monotonic()
parts = (0, 1, 2, 4, 7)
pairs = ((0, 1), (0, 2), (1, 2))
perms = list(permutations(range(3)))
pmaps = [tuple(pairs.index(tuple(sorted((p[u], p[v])))) for u, v in pairs)
         for p in perms]

def join(a, b):
    c = a | b
    return 7 if c.bit_count() >= 2 else c

def tr(a):
    return 2 if a == 7 else int(bool(a))

def accepts(o, a):
    return o & (1 << parts.index(a))

def block(k):
    V = 3 + k
    ed = [(u, v) for v in range(3, V) for u in range(3)] + list(combinations(range(3, V), 2))
    info, rows, weight, reps, lookup, oldnu = [], [], [], [], {}, []
    ids = [-1] * (1 << len(ed))
    for m in range(len(ids)):
        bits = [i for i in range(len(ed)) if m >> i & 1]
        cc = list(range(V))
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
        if not accepts(o, 7):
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
            weight.append(0)
            reps.append(bits)
        ids[m] = lookup[key]
        weight[ids[m]] += 1
    order = sorted(range(len(info)), key=lambda i: (info[i][0], i))
    inv = {old: new for new, old in enumerate(order)}
    maps = []
    for p in perms:
        emap = [1 << ed.index((p[u] if u < 3 else u, v)) for u, v in ed]
        image = np.array([inv[ids[sum(emap[j] for j in reps[i])]] for i in order])
        assert sorted(image) == list(range(len(info)))
        maps.append(image)
    return ([info[i] for i in order],
            [tuple((inv[j], w) for j, w in rows[i]) for i in order],
            [weight[i] for i in order], [[ed[j] for j in reps[i]] for i in order], maps)

A, B = block(2), block(3)
qa = np.array([z[0] for z in A[0]])
qb = np.array([z[0] for z in B[0]])
na, nb = len(qa), len(qb)
qcore = (qa[None, :] + qb[:, None]).ravel()
order = np.argsort(qcore, kind="stable")
inverse = np.argsort(order)
qs = qcore[order]
rotidx = [inverse[(b[:, None]*na + a[None, :]).ravel()[order]] for a, b in zip(A[4], B[4])]
assert all(np.array_equal(qs, qs[p]) for p in rotidx)
arows = [[s for s, w in row if w == 1] for row in A[1]]
aweighted = [[(s, w) for s, w in row if w != 1] for row in A[1]]
corewt = np.outer(B[2], A[2]).astype(np.int64)
layouts = [(int(np.searchsorted(qs, h, "right")),
            np.searchsorted(qa, h-qb, "right").tolist()) for h in range(L+1)]

cc = sorted(((a, b, c, t) for t in range(L//2+1)
             for a in range(L-2*t+1)
             for b in range(min(a, L-2*t-a)+1)
             for c in range(min(b, L-2*t-a-b)+1)),
            key=lambda d: (sum(d), d[3], d))
idx = {c: k for k, c in enumerate(cc)}

@lru_cache(None)
def rotated(c):
    d = tuple(sorted(c[:3], reverse=True)) + c[3:]
    return idx[d], next(ip for ip, pm in enumerate(pmaps)
                        if all(d[pm[i]] == c[i] for i in range(3)))

def part(c):
    v = 0
    for p, n in zip(parts[1:], c):
        if n:
            v = join(v, p)
    return v

erows, last, einfo = [], [-1]*len(cc), []
for k, c in enumerate(cc):
    leaves = [i for i, n in enumerate(c) for _ in range(n)]
    rest = []
    for i in set(leaves):
        v = list(c)
        v[i] -= 1
        rest.append((parts[i+1], part(v)))
    o = sum(1 << j for j, h in enumerate(parts)
            if all(join(h, p) & t == t for t, p in rest))
    einfo.append((sum(c)+c[3], part(c), o))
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
    row = [(*rotated(v), w) for v, w in hist.items()]
    for src, ip, w in row:
        assert src < k
        last[src] = k
    erows.append(row)

m = 19 + 3*L
bits = (factorial(m)//factorial(m-CAP)).bit_length() + m + CAP + 3
X = 1 << bits
mask = X-1
basis = [[(X**i)*(1+X)**(r-1-2*i) for i in range((r-1)//2+1)]
         for r in range(CAP+1)]
halfmask = [(1 << (bits*len(v)))-1 for v in basis]

def solver(r):
    # For F(C)=(-1)^r P(C), let a=sum F(D) over proper positive-rank D.
    # (x-1)F(C)=1-x^r+a(x)-x^r a(1/x). Reverse biased signed digits.
    width = 1 << r.bit_length()
    pad = (X//2)*((X**width-1)//mask)
    shift = bits*(width-1-r)
    constant = 1-X**r
    stages = []
    j = 1
    while j < width:
        low = ((X**width-1)//(X**(2*j)-1))*(X**j-1)
        stages.append((bits*j, low))
        j *= 2
    def solve(a):
        u = a + pad
        for d, low in stages:
            u = ((u & low) << d) | ((u >> d) & low)
        rev = (u-pad) >> shift
        return (constant + a - rev)//mask
    return solve

solvers = [None] + [solver(r) for r in range(1, CAP+1)]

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
            sq = Poly.from_list(list(reversed(g)), symbols("t")).sqf_part()
            return sturm(tuple(map(int, reversed(sq.all_coeffs()))))
        a, b = b, c
        chain.append(b)
    return d, (changes([p[-1]*(-1)**(len(p)-1) for p in chain])
               - changes([p[0] for p in chain]))

def edges(k, i, j):
    leaves = [l for l, w in enumerate(cc[k]) for _ in range(w)]
    return (A[3][i]+[(u+2 if u >= 3 else u, v+2) for u, v in B[3][j]]
            + [(t, 8+h) for h, l in enumerate(leaves)
               for t in (range(3) if l == 3 else pairs[l])])

saved = [None]*len(cc)
seen = [set() for _ in range(CAP+1)]
templates = {}
active_labeled = [[0]*(CAP+1) for _ in range(L+1)]
lastnew = [None]*(CAP+1)
drops = repeated = 0
print("rank cap", CAP, "all-n histogram count", len(cc), flush=True)
for k, c in enumerate(cc):
    n = sum(c)
    qe, pe, oe = einfo[k]
    size, lengths = layouts[L-qe]
    if (pe, oe) not in templates:
        t = np.full((nb, na), -1000, dtype=np.int16)
        for j, (qj, pj, oj) in enumerate(B[0]):
            for i, (qi, pi, oi) in enumerate(A[0]):
                p = join(pi, pj)
                if accepts(oi, join(pj, pe)) and accepts(oj, join(pi, pe)) and accepts(oe, p):
                    t[j, i] = qi+qj-tr(join(p, pe))
        templates[pe, oe] = t
    ranks = templates[pe, oe] + qe
    good = (ranks > 0) & (ranks <= CAP)
    assert not np.any(good.ravel()[order[size:]])
    cnt = np.zeros(CAP+1, dtype=np.int64)
    np.add.at(cnt, ranks[good], corewt[good])
    w = factorial(n)
    for d in c:
        w //= factorial(d)
    w *= len(set(permutations(c[:3])))
    for r, v in enumerate(cnt):
        active_labeled[n][r] += w*int(v)

    ext = np.zeros(size, dtype=object)
    for src, ip, w in erows[k]:
        arr = saved[src][:size] if not ip else saved[src][rotidx[ip][:size]]
        if w == 1:
            ext += arr
        else:
            ext += arr*w
    for src in set(src for src, ip, w in erows[k] if last[src] == k):
        saved[src] = None
    extmat = np.zeros((nb, na), dtype=object)
    extmat.ravel()[order[:size]] = ext
    aa = []
    yy = np.zeros((nb, na), dtype=object) if last[k] > k else None
    memo, intern = {}, {}
    for j, lim in enumerate(lengths):
        if not lim:
            break
        vb = np.zeros(lim, dtype=object)
        for src, w in B[1][j]:
            if w == 1:
                vb += aa[src][:lim]
            else:
                vb += aa[src][:lim]*w
        initial = (vb + extmat[j, :lim]).tolist()
        ff, az = [], []
        for i, r in enumerate(ranks[j, :lim].tolist()):
            va = sum(ff[s] for s in arows[i]) + sum(ff[s]*w for s, w in aweighted[i])
            f = 0
            if 0 < r <= CAP:
                a = initial[i]+va
                key = r, a
                f = memo.get(key)
                if f is None:
                    f = solvers[r](a)
                    memo[key] = f
                    h = -f if r & 1 else f
                    ident = h & halfmask[r]
                    if ident not in seen[r]:
                        seen[r].add(ident)
                        g = gamma(h, r)
                        sd, neg = sturm(g)
                        d = max(i for i, z in enumerate(g) if z)
                        drops += d != len(g)-1
                        repeated += sd < d
                        lastnew[r] = n
                        if sd != neg:
                            print("DEFICIT TO RECHECK", n, r, g, sd, neg, edges(k, i, j), flush=True)
                            raise SystemExit
            ff.append(f)
            az.append(f+va)
        aa.append(np.asarray(az, dtype=object))
        if yy is not None:
            yy[j, :lim] = [intern.setdefault(y, y) for y in vb+aa[-1]]
    if yy is not None:
        saved[k] = yy.ravel()[order[:size]]
    if k+1 == len(cc) or sum(cc[k+1]) != n:
        total = sum(map(len, seen))
        if n <= 3:
            labeled = sum(comb(n,l)*sum(active_labeled[l]) for l in range(n+1))
            assert (labeled, total) == [(130713,547), (787635,2216),
                                        (4320755,7438), (22593071,19288)][n]
        print("active extras through", n, "rank_gamma", total, "drops", drops,
              "repeated", repeated, "seconds", round(monotonic()-start, 2), flush=True)

print("ALL n, ranks 1..18: distinct gamma by rank", [len(s) for s in seen[1:]], flush=True)
print("last active size introducing a new gamma, by rank", lastnew[1:], flush=True)
print("rank 18 labeled states in arbitrary host n: coefficients of binom(n,j), j=0..20",
      [v[CAP] for v in active_labeled], flush=True)
```
