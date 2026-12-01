```python
from fractions import Fraction
from itertools import combinations
from math import comb
from collections import Counter
import numpy as np

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def chow(n, flats):
    levels = [np.array([f for f, r in flats if r == i], dtype=np.int32)
              for i in range(n)]
    full = (1 << (n - 1)) - 1
    flags = [1] + [0] * full
    dp = [None] * n
    for j in range(1, n):
        q = 1 << (j - 1)
        d = np.ones((len(levels[j]), q), dtype=np.int64)
        for i in range(1, j):
            k = 1 << (i - 1)
            inc = (levels[j][:, None] & levels[i]) == levels[i]
            d[:, k:2*k] = inc.astype(np.int64) @ dp[i]
        dp[j] = d
        flags[q:2*q] = list(map(int, d.sum(axis=0)))
    # Each flag count is bounded by the number of ordered r-tuples of edges.
    for j in range(n - 1):
        for s in range(full + 1):
            if s & (1 << j):
                flags[s] -= flags[s ^ (1 << j)]
    g = [0, 0, 0]
    for s in range(1 << (n - 2)):
        if not (s & (s << 1)):
            g[s.bit_count()] += flags[full ^ s]
    a, b, c = g
    assert min(g) > 0
    delta = b*b - 4*a*c
    H = tuple(sum(g[j] * comb(n-1-2*j, k-j) for j in range(3)
                  if 0 <= k-j <= n-1-2*j) for k in range(n))
    return Fraction(delta, b*b), tuple(g), delta, H

def search(n):
    edges = [(n, i) for i in range(n)] + [(i, (i+1) % n) for i in range(n)]
    e = 1 << (2*n)
    rank, cl = [], []
    for x in range(e):
        p = list(range(n+1))
        def root(i):
            while p[i] != i:
                i = p[i]
            return i
        r = 0
        for k in bits(x):
            u, v = map(root, edges[k])
            if u != v:
                p[u] = v
                r += 1
        rank.append(r)
        cl.append(sum(1 << k for k, (u, v) in enumerate(edges) if root(u) == root(v)))
    F = sorted(set(cl), key=lambda f: (rank[f], f))
    I = {f:i for i, f in enumerate(F)}
    R = [rank[f] for f in F]
    U, L, cov, rules = [], [], [], []
    for i, f in enumerate(F):
        U.append(sum(1 << j for j, h in enumerate(F) if f & h == f))
        L.append(sum(1 << j for j, h in enumerate(F) if h != f and f & h == h))
        cov.append(sum(1 << j for j, h in enumerate(F) if R[j] == R[i]+1 and f & h == f))
    for i, f in enumerate(F):
        peers = {}
        for j in range(i+1, len(F)):
            h = F[j]
            m = f & h
            if m not in (f, h) and R[i]+R[j] == rank[m]+rank[f|h]:
                k = I[m]
                peers[k] = peers.get(k, 0) | (1 << j)
        rules.append([(1 << k, peers[k], U[k]) for k in peers])
    bad = sum(1 << i for i, r in enumerate(R) if r <= 1)
    def close(C):
        while True:
            new = 0
            for i in bits(C):
                for mb, peers, upper in rules[i]:
                    if peers & C and not ((C | new) & mb):
                        if upper & bad:
                            return None
                        new |= upper
            if not new:
                return C
            C |= new

    perms = []
    for sign in (-1, 1):
        for off in range(n):
            p = [(off+sign*i) % n for i in range(n)]
            p += [n+(off+sign*i-int(sign < 0)) % n for i in range(n)]
            perms.append([I[sum(1 << p[k] for k in bits(f))] for f in F])
    def canon(indices):
        return min(tuple(sorted(p[i] for i in indices)) for p in perms)
    def cutkey(C):
        if C is None:
            return None
        mins = tuple(i for i in bits(C) if not (L[i] & C))
        return canon(mins) if len(mins) >= 2 else None
    def extflats(C):
        out = []
        for i, f in enumerate(F):
            if (C >> i) & 1:
                out.append((f|e, R[i]))
            else:
                out.append((f, R[i]))
                if not cov[i] & C:
                    out.append((f|e, R[i]+1))
        return out
    def names(gens):
        return tuple(tuple(('s' if k < n else 'rho') + str(k % n)
                           for k in bits(F[i])) for i in gens)

    # Independently enumerate flats by the subset-rank oracle, then use Props. 4.6-4.7.
    def verify(C, H):
        rr = rank + [rank[x] + int(not ((C >> I[cl[x]]) & 1)) for x in range(e)]
        top = 2*e-1
        ff = sorted((rr[x], x) for x in range(2*e)
                    if all(rr[x | (1 << k)] > rr[x] for k in bits(top ^ x)))
        assert ff == sorted((r, f) for f, r in extflats(C))
        lower = [[(j, r-s) for j, (s, h) in enumerate(ff[:i]) if h & f == h]
                 for i, (r, f) in enumerate(ff)]
        for x in range(n+1):
            w = [(-1)**d * sum(x**k for k in range(d+1)) for d in range(n+1)]
            aug = [1]
            for row in lower[1:]:
                aug.append(-sum(w[d]*aug[j] for j, d in row))
            val = sum(v*(-x)**(n-r) for v, (r, _) in zip(aug, ff))
            assert val == sum(h*x**k for k, h in enumerate(H))
    def summarize(label, records):
        scores = []
        for key, (C, gs) in records.items():
            profile = chow(n, extflats(C))
            scores.append((profile, C, gs, key))
        if not scores:
            print(label, 'no surviving cuts', flush=True)
            return []
        best = min(row[0][0] for row in scores)
        winners = [row for row in scores if row[0][0] == best]
        print(label, 'cut_orbits', len(scores), 'different_H', len({row[0][3] for row in scores}),
              'negative_delta', sum(row[0][2] < 0 for row in scores),
              'zero_delta', sum(row[0][2] == 0 for row in scores),
              'minimizing_cut_orbits', len(winners), flush=True)
        for (margin, g, delta, H), C, gs, key in winners:
            verify(C, H)
            print('min', str(margin), 'G', g, 'Delta', delta, 'H low first', H,
                  'generators', names(gs), 'minimal_flat_ranks', dict(Counter(R[i] for i in key)),
                  flush=True)
        return winners

    pool = [i for i, r in enumerate(R) if r in (2, 3)]
    pair_records = {}
    labeled = reps = accepted = 0
    for i, j in combinations(pool, 2):
        f, h = F[i], F[j]
        if R[i]+R[j] == rank[f & h]+rank[f | h]:
            continue
        labeled += 1
        if (i, j) != canon((i, j)):
            continue
        reps += 1
        C = close(U[i] | U[j])
        key = cutkey(C)
        if key is not None:
            accepted += 1
            pair_records.setdefault(key, (C, (i, j)))
    print('WHEEL', n, 'flat_counts', sorted(Counter(R).items()),
          'deletion_profile', chow(n, list(zip(F, R))), flush=True)
    print('nonmodular labeled pairs', labeled, 'pair_orbits', reps,
          'surviving_pair_orbits', accepted, flush=True)
    winners = summarize('pairs', pair_records)
    triples, counts = {}, Counter()
    for _, C, gs, _ in winners:
        for i in pool:
            if i in gs:
                continue
            if (C >> i) & 1:
                counts['unchanged'] += 1
                continue
            D = close(C | U[i])
            key = cutkey(D)
            if key is None:
                counts['atom' if D is None else 'principal'] += 1
            else:
                counts['strict_surviving'] += 1
                triples.setdefault(key, (D, gs+(i,)))
    print('third-generator choices from minimizing cut representatives', dict(counts), flush=True)
    summarize('strict third-generator enlargements', triples)

for n in (5, 6):
    search(n)
```
