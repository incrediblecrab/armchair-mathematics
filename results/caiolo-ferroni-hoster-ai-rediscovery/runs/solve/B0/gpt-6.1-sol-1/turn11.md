```python
# Transversal matroids, their duals, and truncations.
# Exact integer polynomials; numerical suspects receive exact Sturm checks.
import itertools, math, random, time
from collections import Counter
import numpy as np
import sympy as sp

random.seed(337102)
start = time.time()
x = sp.Symbol("x")
counts = Counter()
found = None

def interval(p, d):
    out = [0] * (len(p) + d - 1)
    for i, c in enumerate(p):
        for j in range(d):
            out[i+j] += int(c)
    return out

def accumulate(a, b, c):
    for i, v in enumerate(b):
        a[i] += c * int(v)

def test(h, label):
    assert h == h[::-1]
    d, rem, g = len(h)-1, h[:], []
    for i in range(d//2+1):
        c = rem[i]
        g.append(c)
        for j in range(d-2*i+1):
            rem[i+j] -= c * math.comb(d-2*i, j)
    assert not any(rem) and min(g) >= 0
    while len(g) > 1 and not g[-1]:
        g.pop()
    if len(g) <= 2:
        return None
    scale = (math.log(g[0])-math.log(g[-1]))/(len(g)-1)
    logs = [math.log(c)+i*scale for i, c in enumerate(g)]
    roots = np.polynomial.polynomial.polyroots(
        [math.exp(v-max(logs)) for v in logs]
    )
    if any(abs(z.imag) > 1e-5*max(1, abs(z.real)) for z in roots):
        p = sp.Poly.from_list(g[::-1], x).sqf_part()
        nr = p.count_roots(-sp.oo, 0)
        counts["Sturm checks"] += 1
        if nr < p.degree():
            return label, h, g, (p.degree(), nr)

def analyze(sizes, neighborhoods, dual):
    m = len(sizes)
    states = np.array(list(itertools.product(
        *(range(n+1) for n in sizes))), dtype=np.int16)
    total = states.sum(axis=1)
    ranks = total.copy()
    for I in range(1, 1 << m):
        union, selected = 0, []
        for j in range(m):
            if I >> j & 1:
                union |= neighborhoods[j]
                selected.append(j)
        ranks = np.minimum(ranks, total-states[:, selected].sum(axis=1)
                           + union.bit_count())
    if dual:
        ranks = total-int(ranks[-1])+ranks[::-1]
    r = int(ranks[-1])
    if not 5 <= r <= 20:
        return None
    isflat = np.ones(len(states), dtype=bool)
    ids, stride = np.arange(len(states)), 1
    for j in range(m-1, -1, -1):
        ii = ids[states[:, j] < sizes[j]]
        isflat[ii] &= ranks[ii+stride] > ranks[ii]
        stride *= sizes[j]+1
    fs, rs = states[isflat], ranks[isflat]
    if len(fs) > 1000:
        counts["skipped large type lattices"] += 1
        return None
    order = np.argsort(rs, kind="stable")
    fs, rs = fs[order], rs[order]
    binoms = [np.array([[math.comb(b, a) if a <= b else 0
                        for a in range(n+1)] for b in range(n+1)], dtype=object)
              for n in sizes]
    F = np.zeros((len(fs), r+1), dtype=object)
    sums = [[0]*(k+1) for k in range(r+1)]
    for idx, b in enumerate(fs):
        k = int(rs[idx])
        f = [0]*(k+1)
        if not k:
            f[0] = 1
        else:
            inds = np.flatnonzero(np.all(fs[:idx] <= b, axis=1))
            mult = np.ones(len(inds), dtype=object)
            for j in range(m):
                mult *= binoms[j][int(b[j]), fs[inds, j]]
            for j in range(k):
                which = rs[inds] == j
                if np.any(which):
                    p = (F[inds[which], :j+1]*mult[which, None]).sum(axis=0).tolist()
                    accumulate(f, interval(p, k-j+1), -(-1)**(k-j))
            assert f == f[::-1] and min(f) >= 0
        F[idx, :k+1] = f
        mult = math.prod(math.comb(sizes[j], int(b[j])) for j in range(m))
        accumulate(sums[k], f, mult)
    counts["dual transversal" if dual else "transversal"] += 1
    for t in range(5, r+1):
        h = [0]*t
        for j in range(t):
            accumulate(h, interval(sums[j], t-j), -(-1)**(t-j))
        counts["polynomials"] += 1
        bad = test(h, ("dual" if dual else "primal", sizes, neighborhoods,
                       "truncated rank", t))
        if bad:
            return bad

print("Starting transversal search.", flush=True)
while time.time()-start < 210 and found is None:
    m = random.choice([3, 4, 4, 5])
    sizes = [random.randint(1, 4 if m == 5 else 7) for _ in range(m)]
    right = random.randint(5, max(5, min(18, sum(sizes))))
    neighborhoods = [sum(1 << v for v in random.sample(
        range(right), random.randint(1, right))) for _ in range(m)]
    found = analyze(sizes, neighborhoods, random.random() < 0.5)
print("Counts:", dict(counts))
print("Elapsed:", round(time.time()-start, 2))
print("Counterexample:", found)
```
