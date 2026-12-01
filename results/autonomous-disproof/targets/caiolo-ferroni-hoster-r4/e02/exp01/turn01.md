```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import permutations, product
from math import prod
from time import monotonic

import numpy as np
import sympy as sp

start = monotonic()
t = sp.Symbol("t")
Dmaps = [(0,) + p for p in permutations((1, 2, 3))]

def fiber_map(perm):
    return bytes(sum(1 << perm[d] for d in range(4) if mask >> d & 1)
                 if mask < 16 else mask for mask in range(256))

Dtables = [fiber_map(p) for p in Dmaps]
shifts = [fiber_map(tuple(i ^ d for i in range(4))) for d in (1, 2)]

@lru_cache(None)
def orbits(dim, size):
    # First quotient by transformations fixing D pointwise. Keep the action
    # of GL(D) for a simultaneous, not independent, quotient across wings.
    m = (1 << dim) - 1
    alphabet = [i for i in range(1, 16) if i.bit_count() == size]
    perms = []
    for k in range(dim - 1):
        a, b = 1 << k, 2 << k
        perms.append([((w ^ (a | b)) if bool(w & a) != bool(w & b) else w) - 1
                      for w in range(1, m + 1)])
    perms.append([(w ^ (2 if w & 1 else 0)) - 1 for w in range(1, m + 1)])
    lookup, reps, masses = {}, [], []
    for word in product(alphabet, repeat=m):
        seed = bytes(word)
        if seed in lookup:
            continue
        i = len(reps)
        reps.append(seed)
        lookup[seed] = i
        queue = [seed]
        for x in queue:
            neighbors = [bytes(x[j] for j in p) for p in perms]
            for table in shifts:
                y = bytearray(x)
                y[::2] = x[::2].translate(table)
                neighbors.append(bytes(y))
            for y in neighbors:
                if y not in lookup:
                    lookup[y] = i
                    queue.append(y)
        masses.append(len(queue))
    assert sum(masses) == len(alphabet) ** m
    action = [[lookup[x.translate(table)] for x in reps] for table in Dtables]
    return reps, masses, action

@lru_cache(None)
def ambient(dim):
    n = 1 << (dim + 2)
    spaces = [frozenset((0,))]
    seen = set(spaces)
    for u in spaces:
        for v in range(1, n):
            if v not in u:
                s = u.union(a ^ v for a in u)
                if s not in seen:
                    seen.add(s)
                    spaces.append(s)
    masks = sorted((sum(1 << v for v in u) for u in spaces),
                   key=lambda a: (a.bit_count(), a))
    rank = [a.bit_count().bit_length() - 1 for a in masks]
    down = [[j for j in range(i) if a & masks[j] == masks[j]]
            for i, a in enumerate(masks)]
    cuts = [[a ^ masks[j] for j in down[i] if rank[j] == rank[i] - 1]
            for i, a in enumerate(masks)]
    return masks, rank, down, cuts

@lru_cache(None)
def local(dim, fibers):
    cols = 14
    for w, fiber in enumerate(fibers, 1):
        cols |= fiber << (4 * w)
    masks, rank, down, cuts = ambient(dim)
    typ = [-1] * len(masks)
    index, levels, traces, rows, mobius = {}, [], [], [], []
    for i, u in enumerate(masks):
        if any(not (cols & cut) for cut in cuts[i]):
            continue
        counts = Counter(typ[j] for j in down[i] if typ[j] >= 0)
        key = (rank[i], u & 15, tuple(sorted(counts.items())))
        if key not in index:
            h = index[key] = len(rows)
            levels.append(rank[i])
            traces.append(u & 15)
            mobius.append(-sum(n * mobius[j] for j, n in counts.items())
                          if rank[i] else 1)
            counts[h] = 1
            rows.append(counts)
        typ[i] = index[key]
    assert typ[-1] == len(rows) - 1 and levels[-1] == dim + 2
    z = np.zeros((len(rows), len(rows)), dtype=np.int64)
    for i, row in enumerate(rows):
        for j, n in row.items():
            z[i, j] = n
    return levels, traces, z, mobius[-1]

def gamma(fibers):
    wings = [local(d, f) for d, f in zip((2, 2, 3), fibers)]
    groups = [[] for _ in range(10)]
    for s in (1, 3, 5, 9, 15):
        sd = s.bit_count().bit_length() - 1
        ids = [[i for i, trace in enumerate(w[1]) if trace == s] for w in wings]
        for u in product(*ids):
            r = sum(w[0][i] for w, i in zip(wings, u)) - 2 * sd
            groups[r].append(u)
    groups = [np.array(g, dtype=np.intp).T for g in groups]
    assert groups[0].shape == groups[9].shape == (3, 1)
    # F[r][u,mask] counts flags with those proper ranks below fixed upper
    # tuple u. Each rank-selected flag extends to an ambient complete flag;
    # all these nonnegative int64 counts are bounded by prod(2**j-1,j=1..9).
    F = [None]
    for r in range(1, 10):
        upper = groups[r]
        f = np.ones((upper.shape[1], 1 << (r - 1)), dtype=np.int64)
        for k in range(1, r):
            lower = groups[k]
            z = wings[0][2][upper[0, :, None], lower[0]]
            for j in (1, 2):
                z *= wings[j][2][upper[j, :, None], lower[j]]
            b = 1 << (k - 1)
            f[:, b:2*b] = z @ F[k]
        F.append(f)
    beta = list(map(int, F[9][0]))
    assert beta[1] == 3 + sum(mask.bit_count() for f in fibers for mask in f)
    for j in range(8):
        for m in range(256):
            if m >> j & 1:
                beta[m] -= beta[m ^ (1 << j)]
    assert min(beta) >= 0
    g = [0] * 5
    for s in range(128):
        if not (s & (s << 1)):
            g[s.bit_count()] += beta[255 ^ s]
    # Independent constant-term check: D is a full modular flat in each
    # wing; the parallel-connection characteristic polynomial divides the
    # product of local characteristic polynomials by chi_D squared.
    assert 4 * g[0] == abs(prod(w[3] for w in wings))
    return tuple(g)

@lru_cache(None)
def sturm(g):
    p = sp.Poly.from_list(list(reversed(g)), t, domain=sp.QQ)
    sf = p.sqf_part()
    chain = sf.sturm()
    def variations(signs):
        v = [int(sp.sign(a)) for a in signs if a != 0]
        return sum(a != b for a, b in zip(v, v[1:]))
    left = variations([q.LC() * (-1)**q.degree() for q in chain])
    right = variations([q.eval(0) for q in chain])
    return p.degree(), sf.degree(), left, right

def columns(fs):
    return sorted([1, 2, 3] + [(w << shift) | d
                  for shift, f in zip((2, 4, 6), fs)
                  for w, mask in enumerate(f, 1) for d in range(4) if mask >> d & 1])

def scaled_eval(g, q):
    a, b = q.numerator, q.denominator
    return sum(c * a**k * b**(4-k) for k, c in enumerate(g))

def separators(polys):
    if not polys:
        return
    grid = sorted({-Fraction(i, 8) * Fraction(2)**e
                   for e in range(-10, 7) for i in range(8, 16)})
    neg, pos = [], []
    for q in grid:
        vals = [scaled_eval(g, q) for g in polys]
        if max(vals) < 0:
            neg.append((q, -max(vals)))
        if min(vals) > 0:
            pos.append((q, min(vals)))
    triples = ((a, b, c) for a in neg for b in pos for c in neg if a[0] < b[0] < c[0])
    best = min(triples, key=lambda tri: sum(abs(q.numerator) + q.denominator
                                            for q, _ in tri), default=None)
    if best:
        print("common interior separators:", [str(q) for q, _ in best],
              "min signed denominator^4 * G:", [n for _, n in best],
              "min leading and constant:", min(g[4] for g in polys),
              min(g[0] for g in polys), flush=True)

all_g = set()
for sizes in [(1, 2, 4), (4, 2, 1), (4, 1, 2)]:
    data = [orbits(d, s) for d, s in zip((2, 2, 3), sizes)]
    todo = []
    for ids in product(*(range(len(h[0])) for h in data)):
        images = {tuple(h[2][k][i] for h, i in zip(data, ids)) for k in range(6)}
        if ids != min(images):
            continue
        mass = sum(prod(h[1][i] for h, i in zip(data, image)) for image in images)
        todo.append((ids, mass))
    target = prod(sum(h[1]) for h in data)
    assert sum(n for _, n in todo) == target
    print("fiber sizes", sizes, "representatives", len(todo), "raw assignments", target,
          flush=True)
    tested = 0
    tally = Counter()
    polys = set()
    for j, (ids, mass) in enumerate(todo):
        if monotonic() - start > 264:
            break
        fs = tuple(h[0][i] for h, i in zip(data, ids))
        g = gamma(fs)
        cert = sturm(g)
        deg, sqdeg, vl, vr = cert
        if vl - vr != sqdeg:
            print("CANDIDATE", sizes, ids, columns(fs), g, cert, flush=True)
            raise SystemExit
        if j == 0:
            print("example fibers (4-bit masks)", [list(f) for f in fs],
                  "gamma ascending", g, "Sturm (deg,sqdeg,V(-inf),V(0))", cert,
                  flush=True)
        tested += mass
        tally[cert] += 1
        polys.add(g)
    all_g.update(polys)
    print("completed representatives", sum(tally.values()), "raw assignments", tested,
          "distinct quartics", len(polys), "Sturm histogram", dict(tally),
          "elapsed", round(monotonic()-start, 1), flush=True)
    if tested != target:
        break
print("distinct quartics combined", len(all_g))
separators(all_g)
```
