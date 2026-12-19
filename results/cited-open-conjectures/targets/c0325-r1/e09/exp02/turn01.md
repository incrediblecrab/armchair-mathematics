```python
from itertools import combinations, product
from collections import Counter, defaultdict
from math import gcd, comb
import numpy as np

I = range(4)
edges = list(combinations(I, 2))
E = [tuple(int(i == j) for j in I) for i in I]
B = 15
fixed = (1 << 10) - 1

def primitive(v):
    d = gcd(*v)
    if not d:
        return v
    if next(x for x in v if x) < 0:
        d = -d
    return tuple(x // d for x in v)

def add(a, b, t):
    return tuple(x + t*y for x, y in zip(a, b))

def wedge(a, b):
    return tuple(a[i]*b[j] - a[j]*b[i] for i, j in edges)

def det_from_wedges(x, y):
    return (x[0]*y[5] - x[1]*y[4] + x[2]*y[3]
            + x[3]*y[2] - x[4]*y[1] + x[5]*y[0])

def members(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def pool(g):
    U = {ij: add(E[ij[0]], E[ij[1]], gain)
         for ij, gain in zip(edges, (1, 1, 1) + g)}
    opts = {primitive(add(E[i], u, s))
            for ij, u in U.items() for i in I if i not in ij for s in (-1, 1)}
    opts.update(primitive(add(U[p], U[q], s))
                for p, q in combinations(edges, 2)
                if set(p).isdisjoint(q) for s in (-1, 1))
    v = E + list(U.values()) + sorted(opts)
    assert len(set(map(primitive, v))) == len(v) and len(opts) <= 30
    return v

def line_color_ok(L, blocks):
    counts = [(L & b).bit_count() for b in blocks]
    return counts.count(0) == 2 and 1 in counts

def nice_checks(S, blocks, W):
    def w(i, j):
        return W[min(i,j), max(i,j)]
    for i, j, k, l in product(*(members(b) for b in blocks)):
        if not det_from_wedges(w(i,j), w(k,l)):
            return False, False
    ids = list(members(S))
    flats3 = set()
    for i, j, k in combinations(ids, 3):
        F = (1 << k) | sum(1 << h for h in ids if h != k
                            and not det_from_wedges(w(i,j), w(k,h)))
        if F != S:  # A dependent triple has zero determinant for every h.
            flats3.add(F)
    assert flats3
    # Rank-one flats are singletons; rank two was checked directly.
    flat_ok = all(any((F & b).bit_count() == 1 for b in blocks)
                  for F in flats3 | {S})
    return True, flat_ok

stats = {k: Counter() for k in (3, 4)}
spectra = {k: Counter() for k in (3, 4)}
pool_sizes = Counter()
examples = []
for g in product((-1, 1, 2), repeat=3):
    v = pool(g)
    n = len(v)
    pool_sizes[n-10] += 1
    W = {(i,j): wedge(v[i], v[j]) for i,j in combinations(range(n), 2)}
    line_dict = defaultdict(int)
    for (i,j), wij in W.items():
        line_dict[primitive(wij)] |= (1 << i) | (1 << j)
    lines = list(line_dict.values())
    longlines = [L for L in lines if L.bit_count() >= 3]
    assert sum(comb(L.bit_count(), 2) for L in lines) == comb(n, 2)
    witness_lines = [[L & ~B for L in longlines
                      if (L >> i) & 1 and (L & ~B).bit_count() >= 2] for i in I]
    optbits = [1 << i for i in range(10, n)]
    for k in (3, 4):
        st = stats[k]
        sets = np.fromiter((fixed | sum(c) for c in combinations(optbits, k)),
                           dtype=np.int64, count=comb(n-10, k))
        st["tested_sets"] += len(sets)
        for through_i in witness_lines:
            keep = np.zeros(len(sets), dtype=bool)
            for outside in through_i:
                x = sets & outside
                keep |= (x & (x-1)) != 0
            sets = sets[keep]
        st["four_geometric_witnesses"] += len(sets)
        target_lambda = 18 if k == 3 else 22
        for sm in sets:
            S = int(sm)
            lam = sum((h-1)*(h-2)//2 for L in longlines
                      if (h := (L & S).bit_count()) >= 3)
            spectra[k][lam] += 1
            if lam != target_lambda:
                continue
            st["also_correct_whitney"] += 1
            selected_lines = [m for L in lines if (m := L & S).bit_count() >= 2]
            assert sum(m.bit_count()-1 for m in selected_lines) == (60 if k == 3 else 69)
            outside = S & ~B
            obits = [1 << i for i in members(outside)]
            forbidden = [m for m in selected_lines if not (m & B) and m.bit_count()==2]
            def cliques(size):
                return [m for c in combinations(obits, size)
                        if not any((f & (m := sum(c))) == f for f in forbidden)] if forbidden else [
                            sum(c) for c in combinations(obits, size)]
            # Every pair in an outside block must avoid the two-point lines.
            Aopts = cliques(4)
            Dopts = set(Aopts if k == 3 else cliques(5))
            has_line = has_nice = False
            for A in Aopts:
                rem = outside ^ A
                for p in members(rem):
                    P = 1 << p
                    D = rem ^ P
                    if D not in Dopts or (k == 3 and A > D):
                        continue
                    blocks = (B, P, A, D)
                    if not all(line_color_ok(L, blocks) for L in selected_lines):
                        continue
                    # Every witness line through a basis point now has its
                    # outside pair in a common block, by the two-color check.
                    st["line_partitions"] += 1
                    has_line = True
                    independent, nice = nice_checks(S, blocks, W)
                    st["independent_line_partitions"] += int(independent)
                    if nice:
                        has_nice = True
                        st["nice_partitions"] += 1
                        if len(examples) < 24:
                            examples.append((g, k, [tuple(v[i] for i in members(b))
                                                     for b in blocks]))
            st["line_colorable_sets"] += int(has_line)
            st["nice_sets"] += int(has_nice)

print("distinct optional directions : gain triples", sorted(pool_sizes.items()))
for k in (3,4):
    print("added", k, dict(stats[k]))
    print("lambda2 : count among geometric-witness sets", sorted(spectra[k].items()))
print("first nice all-unsafe basis blocks, with full partitions:", examples)
```
