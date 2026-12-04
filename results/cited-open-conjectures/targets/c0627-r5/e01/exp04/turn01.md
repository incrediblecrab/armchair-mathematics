```python
from itertools import combinations, permutations, product
from collections import Counter
from functools import lru_cache
import numpy as np

def test(r, q):
    n = r + 1
    E = list(combinations(range(n), 2))
    t = len(E)
    full = (1 << n) - 1
    V = range(n)
    masks = range(full + 1)
    bits = np.array([[(a >> i) & 1 for i in V] for a in masks], dtype=np.int16)
    cuts = [(a, b) for a in masks for b in masks if not a & b]
    aa, bb = np.array(cuts).T
    coeff = np.array([
        [int(bool(b & (1 << i)) and not a & (1 << j)) +
         int(bool(b & (1 << j)) and not a & (1 << i)) for i, j in E]
        for a, b in cuts], dtype=np.int16)

    # First try all balanced targets (two 1s, remaining entries 2).
    # If none works, test every remaining admissible target.
    hs = sorted((h for h in product(range(r), repeat=n) if sum(h) == 2*r),
                key=lambda h: (max(h)-min(h), h))
    H = np.array(hs, dtype=np.int16)
    nb = sum(min(h) == 1 and max(h) == 2 for h in hs)
    assert nb == n*(n-1)//2
    sums = H @ bits.T
    fixed = q*(sums[:, aa] - sums[:, bb])
    par = (q*sums) % 2

    @lru_cache(None)
    def components(support):
        adj = [0]*n
        for on, (i, j) in zip(support, E):
            if on:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
        parts = []
        for a, b in cuts:
            rem, row = full ^ (a | b), []
            while rem:
                u = rem & -rem
                front = u
                while front:
                    bit = front & -front
                    front ^= bit
                    new = adj[bit.bit_length()-1] & rem & ~u
                    front |= new
                    u |= new
                row.append(u)
                rem ^= u
            parts.append(row)
        slots = []
        for j in range(max(map(len, parts))):
            ids = np.array([row[j] if j < len(row) else 0 for row in parts])
            cross = np.array([bits[ids, i]*bits[bb, k] + bits[ids, k]*bits[bb, i]
                              for i, k in E], dtype=np.int16).T
            slots.append((ids, cross))
        return slots

    idx = {e:i for i, e in enumerate(E)}
    actions = np.array([[idx[tuple(sorted((p[i], p[j])))] for i,j in E]
                        for p in permutations(V)])
    deficit = t*(q-1) - (2*q-1)*r
    def profiles(left, k, prefix=()):
        if k == 0:
            if left == 0:
                yield bytes(prefix)
            return
        for x in range(max(0, left-(k-1)*(q-1)), min(q-1, left)+1):
            yield from profiles(left-x, k-1, prefix+(x,))

    seen, hist = set(), Counter()
    reps, worst, worst_example = 0, nb+1, None
    secondary = 0
    for d in profiles(deficit, t):
        if d in seen:
            continue
        x = np.frombuffer(d, dtype=np.uint8)
        orbit = {row.tobytes() for row in x[actions]}
        seen.update(orbit)
        weight = len(orbit)
        reps += 1
        m = (q-1)-x.astype(np.int16)
        deg = coeff @ m
        pieces = [(ids, (cross @ m) % 2)
                  for ids, cross in components(tuple(m > 0))]
        def margins(sl):
            D = fixed[sl] + deg
            for ids, p in pieces:
                D -= par[sl][:, ids] ^ p
            return D.min(axis=1)
        good = np.flatnonzero(margins(slice(0, nb)) >= 0)
        g = len(good)
        hist[g] += weight
        if g < worst:
            worst = g
            worst_example = (m.tolist(), [hs[i] for i in good])
        if not g:
            other = margins(slice(nb, None))
            if np.all(other < 0):
                print("COUNTEREXAMPLE", r, q, "lex edges", E, "m", m.tolist(),
                      "histogram of minimum D over cuts for all h",
                      dict(Counter(map(int, np.r_[margins(slice(0, nb)), other]))),
                      flush=True)
                return
            secondary += weight

    # Independent labeled-profile count by coefficient extraction.
    counts = [1] + [0]*deficit
    for _ in E:
        counts = [sum(counts[max(0,j-q+1):j+1]) for j in range(deficit+1)]
    assert len(seen) == sum(hist.values()) == counts[-1]
    print("r,q =", (r,q), "length", (2*q-1)*r, "target", r*q,
          "labeled profiles", len(seen), "vertex-permutation orbits", reps,
          "all candidates have an rq-factor", flush=True)
    print("number of feasible balanced targets -> labeled profiles",
          sorted(hist.items()), "requiring unbalanced target", secondary,
          "worst example (lex m, feasible balanced h)", worst_example, flush=True)

test(4, 9)
test(5, 3)
```
