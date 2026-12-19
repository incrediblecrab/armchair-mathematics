```python
from itertools import combinations
from functools import lru_cache
from fractions import Fraction
from math import gcd
import numpy as np
import networkx as nx

def rot(b, t, n):
    return ((b << t) | (b >> (n - t))) & ((1 << n) - 1)

def points(b, n):
    return tuple(i for i in range(n) if b >> i & 1)

def representatives(n):
    seen = set()
    for b in range(1, 1 << n):
        if b in seen or not 4 <= b.bit_count() < n:
            continue
        for a in range(1, n):
            if gcd(a, n) == 1:
                c = sum(1 << ((a*i) % n) for i in points(b, n))
                seen.update(rot(c, t, n) for t in range(n))
        yield b

@lru_cache(maxsize=16384)
def cut(n, left, right):
    L = [i for i in range(32) if left[i]]
    R = [j for j in range(32) if right[j]]
    g = nx.DiGraph()
    for i in L:
        g.add_edge(64, i, capacity=left[i])
    for j in R:
        g.add_edge(32+j, 65, capacity=right[j])
    for i in L:
        for j in R:
            if not (i & j):
                g.add_edge(i, 32+j, capacity=(1 << n) + 1)
    value, (side, _) = nx.minimum_cut(g, 64, 65)
    X = tuple(i for i in L if i in side)
    D = tuple(j for j in R if any(not (i & j) for i in X))
    gain = sum(left[i] for i in X) - sum(right[j] for j in D)
    assert gain == sum(left) - value >= 0
    return gain, X, D

def run():
    eligible = np.array([i.bit_count() >= 3 for i in range(32)])
    for n in range(6, 15):
        W = [(0,) + z for z in combinations(range(1, n), 5)]
        shifts = np.array(W, dtype=np.int64)
        emb = np.zeros((len(W), 1), dtype=np.int64)
        for t in shifts.T:
            emb = np.concatenate((emb, emb + (1 << t[:, None])), axis=1)
        bc = np.array([i.bit_count() for i in range(1 << n)], dtype=np.int64)
        reps = nonempty = hard = 0
        best = None
        for b in representatives(n):
            reps += 1
            copies = [rot(b, t, n) for t in range(n)]
            unions = np.zeros(1 << n, dtype=np.int64)
            for i, c in enumerate(copies):
                h = 1 << i
                unions[h:2*h] = unions[:h] | c
            w = (1 << (n - bc[unions]))[emb]
            for i in range(6):
                h = 1 << i
                block = w.reshape(len(W), -1, 2*h)
                block[:, :, :h] -= block[:, :, h:]
            star = 1 << (n - b.bit_count())
            right = w[:, 1::2]
            left = w[:, ::2] * eligible
            assert np.all(w >= 0) and np.all(w.sum(1) == 1 << n)
            assert np.all(right.sum(1) == star)
            adds = left.sum(1)
            nonempty += int(np.count_nonzero(adds))

            # An exact cut lower bound: send every left weight to the
            # pivot-only signature when its sink capacity suffices.
            unresolved = np.flatnonzero(adds > right[:, 0])
            hard += len(unresolved)
            for z in unresolved:
                gain, X, D = cut(n, tuple(map(int, left[z])), tuple(map(int, right[z])))
                if gain:
                    X, D = set(X), set(D)
                    family = []
                    for s in range(1 << n):
                        sig = sum(1 << j for j, t in enumerate(W[z])
                                  if s & copies[t] == copies[t])
                        if ((sig >> 1 not in D) if sig & 1 else (sig >> 1 in X)):
                            family.append(s)
                    assert len(family) == star + gain
                    used = [(2*i, w[z, 2*i]) for i in X]
                    kept = [(2*j+1, right[z, j]) for j in range(32)
                            if right[z, j] and j not in D]
                    assert all(a & c for a, _ in used + kept for c, _ in used + kept)
                    print("POSITIVE", n, "B", points(b, n), "W", W[z],
                          "accepted (six-bit signature,weight)", used + kept,
                          "family_size", len(family), "star", star, flush=True)
                    return

            # Record the best actual nonempty take-all modification,
            # separately from the optimum (which permits X empty).
            if len(set(copies)) == n and np.any(adds):
                down = left > 0
                for i in range(5):
                    h = 1 << i
                    block = down.reshape(len(W), -1, 2*h)
                    block[:, :, h:] |= block[:, :, :h]
                dels = (right * down[:, ::-1]).sum(1)
                net = np.where(adds > 0, adds-dels, -(1 << n))
                z = int(np.argmax(net))
                ratio = Fraction(star + int(net[z]), star)
                if best is None or ratio > best[0]:
                    best = (ratio, points(b, n), W[z], int(adds[z]), int(dels[z]), star)
        print("six witnesses: n", n, "affine B reps", reps, "cases", reps*len(W),
              "nonempty-left", nonempty, "needed flow beyond pivot-only", hard,
              "max gain", 0, "best aperiodic take-all (size/star,B,W,add,delete,star)",
              best, flush=True)

run()
```
