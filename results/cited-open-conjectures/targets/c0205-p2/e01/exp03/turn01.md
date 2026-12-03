```python
from collections import Counter
from itertools import combinations
from random import Random
from time import monotonic

import numpy as np
from scipy.optimize import linear_sum_assignment

class Search:
    def __init__(self, m):
        self.m = m
        self.all = z = (1 << m) - 1
        self.bits = bits = [1 << i for i in range(m)]
        masks = range(z + 1)
        self.valid = V = sum(1 << u for u in masks if 1 <= u.bit_count() <= m - 3)
        self.planes = [
            sum(1 << u for u in masks if (u.bit_count() >> j) & 1) & V
            for j in range((2 * m).bit_length())
        ]
        # Bit position U represents the entire left subset U.
        subs = [1]
        for s in range(1, z + 1):
            b = s & -s
            v = subs[s ^ b]
            subs.append(v | (v << b))
        self.miss = [V & subs[z ^ w] for w in masks]
        self.unique = [
            [(b, self.miss[w ^ b] & ~self.miss[b]) for b in bits if b & w]
            for w in masks
        ]
        self.table = np.array([[int(bool(w & b)) for b in bits] for w in masks],
                              dtype=np.int16)
        self.rr = np.arange(m)

    def hall(self, cols):
        # Count |U| + number of columns missing U simultaneously for every U.
        p = self.planes.copy()
        for w in cols:
            carry = self.miss[w]
            j = 0
            while carry:
                old = p[j]
                p[j] = old ^ carry
                carry &= old
                j += 1
        lim = self.m - 3
        gt, tight = 0, self.valid
        for j, plane in enumerate(p):
            if (lim >> j) & 1:
                gt &= plane
                tight &= plane
            else:
                gt |= plane
                tight &= ~plane
        if gt:
            return None
        return [sum(b for b, unique in self.unique[w] if not (tight & unique))
                if w.bit_count() > 4 else 0 for w in cols]

    def evaluate(self, rows, cols):
        F = self.hall(cols)
        if F is None:
            return None
        high = sum(b for b, w in zip(self.bits, rows) if w.bit_count() > 4)
        allowed = [w if w.bit_count() > 4 else w & high for w in cols]
        if not all(allowed):
            return None
        weights = (self.m + 1) * self.table[allowed] + self.table[F]
        _, left = linear_sum_assignment(weights, maximize=True)
        used, covered = divmod(int(weights[self.rr, left].sum()), self.m + 1)
        if used != self.m:
            return None
        score = sum(w.bit_count() for w in F) - covered
        return score, F, tuple(map(int, left))  # matching indexed by right vertex

    def path(self, seed, mode):
        m, z = self.m, self.all
        rng = Random(seed)
        a = rng.randrange(4, m - 3)
        b = m - a + rng.choice([0, 0, 0, 1])
        edges = []
        bias = rng.uniform(0.45, 1.15)
        for i in range(m):
            for j in range(m):
                priority = rng.random()
                if mode == 1 and (i < a) != (j < b):
                    priority += bias
                if mode == 2:
                    # Prefer retaining two dense blocks, but seed cross-block
                    # matchings to allow non-singleton tight Hall witnesses.
                    same = (i < a) == (j < b)
                    if not same:
                        priority += bias
                    elif (i < a and j == i % b) or (
                        i >= a and j == b + (i - a) % (m - b)
                    ):
                        priority += 0.9
                edges.append((priority, i, j))
        rows, cols = [z] * m, [z] * m
        state = self.evaluate(rows, cols)
        best = None
        accepted = 0
        for _, i, j in sorted(edges):
            if not (state[1][j] & (1 << i)):
                continue
            rows[i] ^= 1 << j
            cols[j] ^= 1 << i
            new = self.evaluate(rows, cols)
            if new is None:
                rows[i] ^= 1 << j
                cols[j] ^= 1 << i
                continue
            accepted += 1
            state = new
            key = (state[0], sum(w.bit_count() for w in rows),
                   sum(w.bit_count() for w in state[1]))
            if best is None or key < best[0]:
                best = (key, tuple(rows), state[2], tuple(state[1]), seed, mode)
            if key[0] == 0:
                break
        assert best is not None
        return best, accepted

def direct(m, result):
    key, rows, left, F, seed, mode = result
    D = [sum(1 << left[j] for j in range(m)
             if rows[i] & (1 << j) and left[j] != i) for i in range(m)]
    z = (1 << m) - 1
    deletions = [(s, z ^ sum(1 << i for i in s))
                 for k in range(3) for s in combinations(range(m), k)]
    def reach(start, live, graph):
        seen = todo = 1 << start
        while todo:
            b = todo & -todo
            todo ^= b
            new = graph[b.bit_length() - 1] & live & ~seen
            todo |= new
            seen |= new
        return seen
    assert all(reach(i, live, D) == live for _, live in deletions
               for i in range(m) if live & (1 << i))
    degrees = [(w.bit_count(), sum(bool(row & (1 << i)) for row in D))
               for i, w in enumerate(D)]
    assert all(min(pair) >= 3 and max(pair) > 3 for pair in degrees)
    surplus, witnesses = [], []
    for i, w in enumerate(D):
        for j in range(m):
            if not w & (1 << j):
                continue
            D[i] ^= 1 << j
            for s, live in deletions:
                if i not in s and j not in s and not (reach(i, live, D) & (1 << j)):
                    witnesses.append((i, j, s))
                    break
            else:
                surplus.append((i, j))
            D[i] ^= 1 << j
    predicted = sorted((i, left[j]) for j, w in enumerate(F)
                       for i in range(m) if w & (1 << i) and i != left[j])
    assert surplus == predicted and len(surplus) == key[0]
    print("BEST", m, "seed/mode", (seed, mode), "score/edges/|F|", key,
          "bipartite_row_masks", rows, "right_to_left_matching", left,
          "D_out_masks", D, "degrees(out,in)", degrees, "S_passed", len(deletions),
          "critical", len(witnesses), "surplus_arcs", surplus, flush=True)
    if not surplus:
        print("ARC_CERTIFICATES (tail,head,S)", witnesses, flush=True)

engines = {m: Search(m) for m in (9, 10, 11)}
for m, E in engines.items():
    band = [sum(1 << ((j - d) % m) for d in range(4)) for j in range(m)]
    assert E.hall(band) == [0] * m
    bandrows = [sum(1 << ((i + d) % m) for d in range(4)) for i in range(m)]
    assert E.evaluate(bandrows, band) is None
print("Band controls passed at 9,10,11.", flush=True)

hist = {(m, h): Counter() for m in engines for h in range(3)}
best = {}
states = Counter()
start = monotonic()
found = False
for rep in range(2048):
    for m, E in engines.items():
        for h in range(3):
            seed = 261014979 + 100000 * rep + 100 * m + h
            obj, n = E.path(seed, h)
            hist[m, h][obj[0][0]] += 1
            states[m] += n
            if m not in best or obj[0] < best[m][0]:
                best[m] = obj
            if obj[0][0] == 0:
                found = True
                break
        if found:
            break
    if found or monotonic() - start > 215:
        break
for (m, h), counts in hist.items():
    if counts:
        print("order/mode", m, h, "paths", sum(counts.values()),
              "path-minimum score histogram", sorted(counts.items()))
for m, obj in best.items():
    print("order", m, "accepted deletion states", states[m])
    direct(m, obj)
```
