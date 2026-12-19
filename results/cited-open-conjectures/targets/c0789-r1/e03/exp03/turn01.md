```python
from itertools import combinations, permutations
from collections import Counter
import numpy as np

q = 43
r = [pow(4, i, q) for i in range(7)]
layers = np.repeat(np.arange(7), [6, 2, 2, 1, 2, 1, 1])
ruler = np.array([0, 1, 4, 10, 12, 17])
lags = [np.where((layers[:, None] - layers[None, :]) % 7 == d)
        for d in (1, 2, 3)]
assert all(len(u) == 29 for u, v in lags)

# Encode (x,i) as 43*i+x. Return u*v^{-1}.
def diff(u, v):
    i, x = divmod(u, q)
    j, y = divmod(v, q)
    d = (i - j) % 7
    return q*d + (x - r[d]*y) % q

def cover(X):
    positive = {diff(a, b) for a, b in permutations(X, 2)}
    assert len(positive) == 210 and 0 not in positive
    rows = {}
    for y in range(301):
        S = {diff(x, y) for x in X} | {diff(y, x) for x in X}
        if len(S) == 30 and 0 not in S:
            rows[y] = S

    def search(remaining, used, chosen):
        if not remaining:
            assert len(chosen) == 10 and len(used) == 300
            return chosen
        options = {e: [] for e in remaining}
        for y, S in rows.items():
            if not S <= remaining:
                continue
            extra = {diff(y, z) for z in chosen} | {diff(z, y) for z in chosen}
            if len(extra) != 2*len(chosen) or extra & used:
                continue
            for e in S:
                options[e].append((y, extra))
        for y, extra in min(options.values(), key=len):
            found = search(remaining - rows[y], used | extra, chosen + [y])
            if found is not None:
                return found
        return None

    return search(set(range(1, 301)), positive, [])

def certify(X, Y):
    D = list(X) + [301+y for y in Y]
    hist = Counter(301*((a//301) ^ (b//301)) + diff(a%301, b%301)
                   for a, b in permutations(D, 2))
    assert hist == Counter(g for g in range(602) if g not in (0, 301))
    N = np.zeros((602, 602), dtype=np.int16)
    for g in range(602):
        i, x = divmod(g%301, q)
        for h in D:
            j, y = divmod(h%301, q)
            col = 301*((g//301) ^ (h//301)) + q*((i+j)%7) + (x+r[i]*y)%q
            N[g, col] = 1
    I = np.eye(602, dtype=np.int16)
    assert np.all(N.sum(0) == 25) and np.all(N.sum(1) == 25)
    assert np.array_equal(N @ N.T, 24*I + 1 - np.roll(I, 301, axis=1))
    print("CERTIFIED marks (x,i,parity):",
          [(h%43, (h%301)//43, h//301) for h in D])
    print("Off-diagonal histogram: 0 at 0 and 301; 1 at all other 600 elements.")

affines = set()
passed = np.zeros(3, dtype=np.int64)
hist = np.zeros(211, dtype=np.int64)
best = -1
extensions = 0

for a in range(1, q):
    base = (a*ruler) % q
    gaps = {min((int(x)-int(y))%q, (int(y)-int(x))%q)
            for x, y in combinations(base, 2)}
    assert len(gaps) == 15
    triples = list(permutations(sorted(set(range(1, 22)) - gaps), 3))
    G = np.repeat(np.array(triples, dtype=np.int16), q, axis=0)
    B = np.tile(np.arange(q), len(triples))
    A = np.empty((len(B), 15), dtype=np.int16)
    A[:, :6] = (base + B[:, None]) % q
    affines.update(tuple(sorted(row)) for row in A[:q, :6])
    col = 6
    for i in range(1, 7):
        c = r[(2*i) % 7]
        if i in (1, 2, 4):
            h = 22*G[:, (1, 2, 4).index(i)]  # 22 is 1/2 modulo 43
            A[:, col] = (c-h) % q
            A[:, col+1] = (c+h) % q
            col += 2
        else:
            A[:, col] = c
            col += 1

    live = np.ones(len(B), dtype=bool)
    score = np.full(len(B), 36)  # 18 distinct undirected gaps at lag zero
    for d, (u, v) in enumerate(lags, 1):
        residues = np.sort((A[:, u] - r[d]*A[:, v]) % q, axis=1)
        distinct = 1 + np.count_nonzero(np.diff(residues, axis=1), axis=1)
        score += 2*distinct  # the inverse lag has the same distinct count
        live &= distinct == 29
        passed[d-1] += live.sum()
    hist += np.bincount(score, minlength=211)
    k = int(score.argmax())
    if int(score[k]) > best:
        best = int(score[k])
        best_params = (a, int(B[k]), *map(int, G[k]))
        X = list(map(int, 43*layers + A[k]))
        assert len({diff(x, z) for x, z in permutations(X, 2)}) == best
    for k in np.flatnonzero(live):
        X = list(map(int, 43*layers + A[k]))
        Y = cover(X)
        if Y is not None:
            extensions += 1
            certify(X, Y)

assert len(affines) == 43*42 and hist.sum() == len(affines)*120
assert passed[-1] == hist[210]
print("Distinct positive sets:", int(hist.sum()))
print("Surviving cumulative lag tests (1), (1,2), (1,2,3):", passed.tolist())
print("Best distinct ordered positive differences out of 210:", best,
      "attained by", int(hist[best]), "sets; one (a,b,g1,g2,g4):", best_params)
print("Positive sets admitting a constrained ten-set cover:", extensions)
```
