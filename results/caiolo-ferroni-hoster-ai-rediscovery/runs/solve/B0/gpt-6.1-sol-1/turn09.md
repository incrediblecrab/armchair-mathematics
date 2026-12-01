```python
# Transversal matroids with clone classes, their duals, and truncations.
# Hall's rank formula and incidence calculations use exact integers.
import itertools, math, random, time
from collections import Counter
import numpy as np
import sympy as sp

start = time.time()
random.seed(337102)
x = sp.Symbol("x")
counts = Counter()
best = (float("inf"), None)

def addto(a, b, c=1):
    for i, v in enumerate(b):
        a[i] += c * int(v)

def interval(p, d):
    a = [0] * (len(p) + d - 1)
    for i, c in enumerate(p):
        for j in range(d):
            a[i+j] += int(c)
    return a

def gamma(h):
    assert h == h[::-1], h
    rem = h[:]
    d = len(h)-1
    g = []
    for i in range(d//2+1):
        a = rem[i]
        g.append(a)
        for j in range(d-2*i+1):
            rem[i+j] -= a * math.comb(d-2*i, j)
    assert not any(rem)
    return g

def test(h, label):
    global best
    g = gamma(h)
    assert min(g) >= 0, (label, h, g)
    if len(g) < 3 or not g[-1]:
        return None
    d = len(g)-1
    if d == 2:
        ratio = g[1]**2 / (4*g[0]*g[2])
        if ratio < best[0]:
            best = ratio, (label, h, g)
    s = (math.log(g[0])-math.log(g[-1]))/d
    logs = [math.log(c)+i*s if c else -math.inf for i, c in enumerate(g)]
    m = max(logs)
    roots = np.polynomial.polynomial.polyroots([math.exp(v-m) for v in logs])
    if any(abs(z.imag) > 1e-5*max(1, abs(z.real)) for z in roots):
        p = sp.Poly.from_list(g[::-1], x).sqf_part()
        nr = p.count_roots(-sp.oo, 0)
        counts["exact_suspicions"] += 1
        if nr < p.degree():
            result = label, h, g, (p.degree(), nr)
            print("EXACT FAILURE:", result, flush=True)
            return result
    return None

def analyze(sizes, neighborhoods, do_dual):
    m = len(sizes)
    states = np.array(
        list(itertools.product(*(range(n+1) for n in sizes))),
        dtype=np.int16
    )
    total = states.sum(axis=1)
    ranks = total.copy()
    # Hall rank = min_I (number selected outside I + |N(I)|).
    for I in range(1, 1 << m):
        union = 0
        selected = []
        for j in range(m):
            if I >> j & 1:
                union |= neighborhoods[j]
                selected.append(j)
        ranks = np.minimum(
            ranks, total-states[:, selected].sum(axis=1)+union.bit_count()
        )
    if do_dual:
        ranks = total-int(ranks[-1])+ranks[::-1]
    rank = int(ranks[-1])
    if rank < 5 or rank > 22:
        return None

    stride = 1
    isflat = np.ones(len(states), dtype=bool)
    ids = np.arange(len(states))
    for j in range(m-1, -1, -1):
        ii = ids[states[:, j] < sizes[j]]
        isflat[ii] &= ranks[ii+stride] > ranks[ii]
        stride *= sizes[j]+1
    fs = states[isflat]
    rs = ranks[isflat]
    if len(fs) > 1800:
        counts["large_lattice"] += 1
        return None
    order = np.argsort(rs, kind="stable")
    fs, rs = fs[order], rs[order]

    binoms = [
        np.array([
            [math.comb(b, a) if a <= b else 0 for a in range(n+1)]
            for b in range(n+1)
        ], dtype=object)
        for n in sizes
    ]
    F = np.zeros((len(fs), rank+1), dtype=object)
    aggregates = [[0]*(k+1) for k in range(rank+1)]
    for idx, b in enumerate(fs):
        k = int(rs[idx])
        if k == 0:
            f = [1]
        else:
            inds = np.flatnonzero(np.all(fs[:idx] <= b, axis=1))
            mult = np.ones(len(inds), dtype=object)
            for j in range(m):
                mult *= binoms[j][int(b[j]), fs[inds, j]]
            sums = [[0]*(j+1) for j in range(k)]
            for j in range(k):
                which = rs[inds] == j
                if np.any(which):
                    sums[j] = (
                        F[inds[which], :j+1] * mult[which, None]
                    ).sum(axis=0).tolist()
            f = [0]*(k+1)
            for j, p in enumerate(sums):
                addto(f, interval(p, k-j+1), -(-1)**(k-j))
            assert f == f[::-1] and min(f) >= 0
        F[idx, :k+1] = f
        multiplicity = math.prod(
            math.comb(sizes[j], int(b[j])) for j in range(m)
        )
        addto(aggregates[k], f, multiplicity)

    label = (
        "dual transversal" if do_dual else "transversal",
        sizes, neighborhoods
    )
    counts[label[0]] += 1
    for t in range(5, rank+1):
        h = [0]*t
        for j in range(t):
            addto(h, interval(aggregates[j], t-j), -(-1)**(t-j))
        counts["polynomials"] += 1
        result = test(h, (label, "truncation rank", t))
        if result:
            return result
    return None

found = None
while time.time()-start < 225 and found is None:
    m = random.choice([3, 4, 4, 5, 5, 6])
    sizes = [random.randint(1, 4 if m > 4 else 7) for _ in range(m)]
    right = random.randint(5, min(20, sum(sizes))) if sum(sizes) >= 5 else 5
    neighborhoods = []
    for j in range(m):
        degree = random.randint(1, right)
        neighborhoods.append(
            sum(1 << v for v in random.sample(range(right), degree))
        )
    found = analyze(sizes, neighborhoods, random.random() < .5)

print("COUNTS:", dict(counts))
print("Best quadratic gamma discriminant ratio:", best)
print("SECONDS:", round(time.time()-start, 2))
print("FOUND:", found)
```
