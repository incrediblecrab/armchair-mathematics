```python
from itertools import product, combinations
from collections import Counter
from fractions import Fraction
from math import comb
import numpy as np
from scipy.sparse import csr_matrix

def pg(q, n):
    return [v for v in product(range(q), repeat=n)
            if next((a for a in v if a), 0) == 1]

def dot(a, b):
    return sum(x*y for x, y in zip(a, b))

def generators(q, forms):
    index = {v: i for i, v in enumerate(forms)}
    perms = []
    for axis, n in [(0, 2), (1, 3)]:
        ops = [('swap', i, i+1) for i in range(n-1)] + [('add', 0, 1)]
        if q > 2:
            ops.append(('neg', 0, 0))
        for op, i, j in ops:
            perm = []
            for v in forms:
                a = np.array(v).reshape(2, 3)
                b = a if axis == 0 else a.T
                if op == 'swap':
                    b[[i, j]] = b[[j, i]]
                elif op == 'add':
                    b[i] += b[j]
                else:
                    b[i] *= -1
                w = tuple(int(z) % q for z in a.flat)
                scale = pow(next(z for z in w if z), -1, q)
                perm.append(index[tuple(z*scale % q for z in w)])
            assert len(set(perm)) == len(forms)
            perms.append(perm)
    return perms

def section_orbits(q, forms, outside, full):
    perms = generators(q, forms)
    m = len(forms)
    if q == 2:
        # All survivors of two distinct sections lie in ker(A-B).
        index = {v: i for i, v in enumerate(forms)}
        for i, j in combinations(range(m), 2):
            k = index[tuple(x ^ y for x, y in zip(forms[i], forms[j]))]
            assert not (outside[i] & outside[j] & outside[k])
        print("q=2 nonspanning pairs/triples:", comb(m, 2), comb(m, 3))
    reps, owners = [], {}
    for d in range(2 if q == 2 else 3):
        visited = set()
        sizes = []
        for seed in combinations(range(m), d):
            if seed in visited:
                continue
            visited.add(seed)
            stack = [seed]
            masks = set()
            count = 0
            while stack:
                v = stack.pop()
                count += 1
                R = full
                for i in v:
                    R &= outside[i]
                masks.add(R)
                for p in perms:
                    u = tuple(sorted(p[i] for i in v))
                    if u not in visited:
                        visited.add(u)
                        stack.append(u)
            sizes.append(count)
            R = full
            for i in seed:
                R &= outside[i]
            if R in owners:
                assert all(owners.get(x) == owners[R] for x in masks)
            else:
                assert all(x not in owners for x in masks)
                for x in masks:
                    owners[x] = len(reps)
                reps.append((seed, R))
        assert sum(sizes) == len(visited) == comb(m, d)
        print("q, sections, labeled cases, form-set orbit sizes:",
              q, d, sum(sizes), sorted(sizes))
    print("q, distinct retained sets, retained-set orbits:", q, len(owners), len(reps))
    return reps

def ambient(points, forms, q):
    # A span is keyed by the bitset of ambient hyperplanes containing it.
    kernels = [sum(1 << i for i, f in enumerate(forms) if dot(p, f) % q == 0)
               for p in points]
    sigs = [{(1 << len(forms))-1}]
    for k in range(6):
        sigs.append({h for s in sigs[-1] for p in kernels if (h := s & p) != s})
    assert sigs[6] == {0}
    levels = [sorted(sum(1 << i for i, p in enumerate(kernels) if s & p == s)
                     for s in level) for level in sigs]
    assert all(len(set(level)) == len(level) for level in levels)
    print("q, full Segre flats by rank:", q, list(map(len, levels)), flush=True)
    arrays = [np.array(level, dtype=np.uint64) for level in levels]
    inc = {}
    for k in range(1, 7):
        for j in range(k):
            low = arrays[j]
            rows = [np.flatnonzero((low & u) == low) for u in arrays[k]]
            ptr = np.cumsum([0] + [len(row) for row in rows], dtype=np.int32)
            ix = np.concatenate(rows).astype(np.int32)
            inc[k, j] = csr_matrix((np.ones(len(ix), dtype=np.int64), ix, ptr),
                                   shape=(len(rows), len(low)))
    return levels, inc

def polynomial(levels, inc, R):
    # The first occurrence of an intersection with R is its unique spanning flat.
    seen, marks = set(), []
    for level in levels:
        projected = [u & R for u in level]
        keep = np.array([v not in seen for v in projected], dtype=bool)
        assert len({v for v, m in zip(projected, keep) if m}) == int(keep.sum())
        marks.append(keep)
        seen.update(projected)
    assert marks[6].tolist() == [True]

    F = [np.ones((1, 1), dtype=np.int64)]
    flags = [None]
    for k in range(1, 7):
        fk = np.zeros((len(levels[k]), k+1), dtype=np.int64)
        chains = np.zeros((len(levels[k]), 1 << (k-1)), dtype=np.int64)
        chains[:, 0] = 1
        for j in range(k):
            gap = k-j
            contribution = (-1)**(gap+1) * (inc[k, j] @ F[j])
            for i in range(gap+1):
                fk[:, i:i+j+1] += contribution
            if j:
                chains[:, (1 << (j-1)):(1 << j)] = inc[k, j] @ flags[j]
        fk *= marks[k][:, None]
        assert np.array_equal(fk, fk[:, ::-1])
        F.append(fk)
        flags.append(chains * marks[k][:, None])
    h = [0]*7
    for j in range(7):
        gap = 6-j
        for i, coeff in enumerate(F[j].sum(axis=0)):
            h[gap+i] += (-1)**gap * int(coeff)
    assert h[6] == 0 and h[:6] == h[:6][::-1]
    a = h[0]
    b = h[1]-5*a
    c = h[2]-10*a-3*b

    # Independent coefficient check: flag f -> flag h -> Theorem 4.9.
    beta = list(map(int, flags[6][0]))
    for i in range(5):
        for t in range(32):
            if t & (1 << i):
                beta[t] -= beta[t ^ (1 << i)]
    assert min(beta) >= 0
    g = [0, 0, 0]
    for t in range(16):
        if not (t & (t << 1)):
            g[t.bit_count()] += beta[31 ^ t]
    assert g == [a, b, c]
    return a, b, c

records = []
for q in (2, 3):
    points = [tuple(x*y % q for x in u for y in v)
              for u in pg(q, 2) for v in pg(q, 3)]
    forms = sorted(pg(q, 6), key=lambda v: (sum(bool(x) for x in v), tuple(-x for x in v)))
    outside = [sum(1 << i for i, p in enumerate(points) if dot(p, f) % q)
               for f in forms]
    full = (1 << len(points))-1
    reps = section_orbits(q, forms, outside, full)
    levels, inc = ambient(points, forms, q)
    for seed, R in reps:
        matrices = tuple(''.join(map(str, forms[i][:3]))+'/'+''.join(map(str, forms[i][3:]))
                         for i in seed)
        a, b, c = polynomial(levels, inc, R)
        assert min(a, b, c) > 0
        delta = b*b-4*a*c
        ratio = Fraction(delta, b*b)
        records.append((ratio, q, matrices, R.bit_count(), a, b, c, delta))
        print("orbit q, matrices, n, gamma, delta:", q, matrices, R.bit_count(),
              (a, b, c), delta, flush=True)

for label, group in [('all', records)] + [
    ((q, d), [r for r in records if r[1] == q and len(r[2]) == d])
    for q in (2, 3) for d in range(2 if q == 2 else 3)]:
    lo = min(r[0] for r in group)
    print("scope, orbit count, distinct gamma, minimum ratio, minimizers:",
          label, len(group), len({r[4:7] for r in group}), str(lo),
          [r[1:] for r in group if r[0] == lo])
for t in map(Fraction, ['-1/8', '-1/4', '-1/3', '-1/2', '-2/3', '-1', '-2']):
    mx = max(a+b*t+c*t*t for _, _, _, _, a, b, c, _ in records)
    print("cut, maximum G(cut):", t, mx)
```
