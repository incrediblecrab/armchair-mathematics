```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from itertools import combinations, product
from math import lcm
from time import monotonic
import numpy as np
from scipy.optimize import linprog

# Keep the prescribed row lengths, but remove the restriction on content.
@cache
def increments(n, caps):
    if len(caps) == 1:
        return ((n,),) if n <= caps[0] else ()
    return tuple((v,) + tail
                 for v in range(max(0, n-sum(caps[1:])), min(n, caps[0])+1)
                 for tail in increments(n-v, caps[1:]))

@cache
def step(n, u):
    caps = (n,) + tuple(a-b for a, b in zip(u, u[1:]))
    return tuple((v, tuple(a+b for a, b in zip(u, v)))
                 for v in increments(n, caps))

@cache
def need(a, b):
    p = q = 0
    m = max(0, sum(b)-sum(a))
    for x, y in zip(a, b):
        q += y
        m = max(m, q-p)
        p += x
    return m

def catalog(d):
    out = defaultdict(list)
    def visit(i, u, x, t):
        if i == 8:
            out[tuple(v for v in u if v)].append((x, t))
            return
        for v, w in step(d[i], u):
            visit(i+1, w, x+(v,), t+((need(x[-1], v),) if i else ()))
    visit(0, (0,)*8, (), ())
    return out

def three_profiles(records, grid):
    n = len(records)
    masks = []
    for i, rg in enumerate(grid):
        bits = [0] * (rg.stop)
        for j, (_, t) in enumerate(records):
            bits[t[i]] |= 1 << j
        for y in range(1, len(bits)):
            bits[y] |= bits[y-1]
        masks.append(bits)
    out = {}
    def visit(i, mask, g):
        if mask.bit_count() < 3:
            return
        if i == 7:
            if mask.bit_count() == 3:
                out[g] = mask
            return
        for y in grid[i]:
            visit(i+1, mask & masks[i][y], g+(y,))
    visit(0, (1 << n)-1, ())
    return out

def slack(x, g):
    a, b = x.cumsum(0), x.cumsum(1)
    return np.concatenate((x.ravel(), ((a-x)[:, :-1]-a[:, 1:]).ravel(),
                           (np.array(g)[:, None]+(b-x)[:-1]-b[1:]).ravel()))

@cache
def normals(k):
    cols = []
    for i, j in product(range(7), range(k-1)):
        x = np.zeros((8, k), dtype=np.int64)
        x[i,j] = x[-1,-1] = 1
        x[i,-1] = x[-1,j] = -1
        cols.append(slack(x, (0,)*7))
    return np.array(cols).T

def rank_mod(a):
    p = 1009
    a = a.copy() % p
    r = 0
    for j in range(a.shape[1]):
        nz = np.flatnonzero(a[r:, j])
        if len(nz):
            s = r + int(nz[0])
            a[[r,s]] = a[[s,r]]
            b = a[r+1:,j:j+1] * pow(int(a[r,j]), -1, p) % p
            a[r+1:] = (a[r+1:]-b*a[r]) % p
            r += 1
    return r

@cache
def proves_plane(k, tight, h):
    w = np.unique(normals(k)[list(tight)], axis=0)
    w = w[w.any(axis=1)]
    if rank_mod(w) != 7*(k-1)-h:
        return False
    sol = linprog(np.ones(len(w)), A_eq=w.T, b_eq=np.zeros(w.shape[1]),
                  bounds=(1, None), method="highs")
    if not sol.success:
        return False
    f = [Fraction(float(t)).limit_denominator(100000) for t in sol.x]
    den = lcm(*(v.denominator for v in f))
    z = np.array([v.numerator*(den//v.denominator) for v in f], dtype=object)
    return min(z) > 0 and not (w.astype(object).T @ z).any()

def classify(x, g):
    s = np.stack([slack(a, g) for a in x])
    assert np.min(s) >= 0
    mid = next((i for i in range(3) if np.array_equal(3*x[i], x.sum(0))), None)
    h = 2 if mid is None else 1
    tight = tuple(map(int, np.flatnonzero((s == 0).all(axis=0))))
    if not proves_plane(x.shape[2], tight, h):
        return h, False
    if h == 2:
        return h, all(((s[i] > 0) & (s[(i+1)%3] == 0) &
                       (s[(i+2)%3] == 0)).any() for i in range(3))
    i, j = [i for i in range(3) if i != mid]
    return h, bool(((s[i] == 0) & (s[j] > 0)).any() and
                   ((s[j] == 0) & (s[i] > 0)).any())

def doubled_arrays(d, mu, g):
    target = tuple(2*v for v in mu)
    @cache
    def visit(i, u, last):
        if i == 8:
            assert u == target
            return ((),)
        n = 2*d[i]
        caps = (target[0]-u[0],) + tuple(
            min(target[j]-u[j], u[j-1]-u[j]) for j in range(1, len(mu)))
        return tuple((v,)+rest for v in increments(n, caps)
                     if not i or need(last,v) <= 2*g[i-1]
                     for rest in visit(i+1, tuple(a+b for a,b in zip(u,v)), v))
    val = visit(0, (0,)*len(mu), ())
    visit.cache_clear()
    return val

def survivors(records, mask, k):
    x = []
    while mask:
        bit = mask & -mask
        x.append(records[bit.bit_length()-1][0])
        mask ^= bit
    return np.array(x, dtype=np.int64)[:,:,:k]

start = monotonic()
tot, maximal, all_profiles, by_mu = Counter(), Counter(), Counter(), Counter()
pending, examples = [], {}
for no, big in enumerate(combinations(range(8), 2), 1):
    d = tuple(4 if i in big else 1 for i in range(8))
    groups = catalog(d)
    grid = tuple(range(max(0,b-a), b+1) for a,b in zip(d,d[1:]))
    tot["orders"] += 1
    tot["gap_content_pairs_with_ballot_content"] += np.prod(
        [len(v) for v in grid]).item() * len(groups)
    tot["ballot_arrays_before_gap_constraints"] += sum(map(len, groups.values()))
    for mu, records in groups.items():
        if len(records) < 3:
            continue
        profiles = three_profiles(records, grid)
        if not profiles:
            continue
        by_mu[mu] += len(profiles)
        tot["base_three"] += len(profiles)
        tot["distinct_survivor_triples_within_order_and_content"] += len(set(profiles.values()))
        upper = defaultdict(list)
        for g, mask in profiles.items():
            if any(g[:i]+(g[i]+1,)+g[i+1:] in profiles for i in range(7)):
                continue
            x = survivors(records, mask, len(mu))
            h, cert = classify(x, g)
            if cert:
                h2 = 4+h
            else:
                zz = doubled_arrays(d, mu, g)
                h2 = len(zz)
                if h2 not in (5,6):
                    lam = tuple(sum(g[i:]) for i in range(8))
                    nu = tuple(a+b for a,b in zip(lam,d))
                    print("COUNTEREXAMPLE:", lam, mu, nu, "gaps", g,
                          "base arrays", x.tolist(), "H(2)", h2, "doubled arrays", zz,
                          flush=True)
                    raise SystemExit
                if len(pending) < 8:
                    pending.append((d, mu, g, h, h2))
            maximal[h, cert, h2] += 1
            upper[mask].append((g, h, cert))
        for g, mask in profiles.items():
            cover = [(h, cert) for m,h,cert in upper[mask]
                     if all(a <= b for a,b in zip(g,m))]
            assert cover
            h = cover[0][0]
            cert = any(c for _,c in cover)
            all_profiles[h,cert] += 1
            if (h,cert) not in examples:
                lam = tuple(sum(g[i:]) for i in range(8))
                nu = tuple(a+b for a,b in zip(lam,d))
                examples[h,cert] = (lam,mu,nu,g)
    if no % 7 == 0:
        print("orders", no, "seconds", round(monotonic()-start,1),
              "base_three", tot["base_three"], "maximal", dict(maximal), flush=True)
    if monotonic()-start > 265:
        break
print("TOTAL", dict(tot), "contents with hits", len(by_mu), flush=True)
print("maximal (base dimension, convex-hull certified, H2)", dict(maximal))
print("all profiles (base dimension, convex-hull certified)", dict(all_profiles))
print("reference subset", {m:by_mu[m] for m in ((6,5,2,1),(6,5,3))})
print("examples (lambda,mu,nu,g)", examples)
print("first unresolved (d,mu,g,dimension,H2)", pending)
```
