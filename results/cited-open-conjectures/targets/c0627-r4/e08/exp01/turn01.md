```python
from itertools import product, combinations
from collections import Counter, defaultdict
import numpy as np

# Point IDs are base-3 integers, most significant coordinate first.
V = np.array(list(product(range(3), repeat=4)), dtype=np.int16)
powers = np.array([27, 9, 3, 1])
add = (((V[:, None] + V) % 3) @ powers).tolist()
sub = (((V[:, None] - V) % 3) @ powers).tolist()
neg = sub[0]

def cap_levels(d):
    n = 3**d
    X = V[:n, -d:]
    p = powers[-d:]
    normals = [v for v in X[1:] if next(x for x in v if x) == 1]
    dots = X @ np.array(normals).T % 3
    inc = (dots[:, :, None] == np.arange(3)).reshape(n, -1).astype(np.uint64)
    weights = np.array([pow(64, j, 2**64) for j in range(12)], dtype=np.uint64)

    def signature(S):
        I = inc[list(S)]
        K = ((I * weights[I.sum(axis=0).astype(int)]) @ I.T).tolist()
        labels = [tuple(sorted(row)) for row in K]
        return tuple(sorted(labels)), labels, K

    def prepare(S, labels, K):
        B = []
        span = set()
        while len(B) < d + 1:
            def color(i):
                return labels[i], tuple(K[i][b] for b in B)
            C = list(map(color, range(len(S))))
            freq = Counter(C)
            i = min((i for i, x in enumerate(S) if x not in span),
                    key=lambda i: (freq[C[i]], i))
            if not B:
                span = {S[i]}
            else:
                v = sub[S[i]][S[B[0]]]
                span |= {add[x][a] for x in span for a in (v, neg[v])}
            B.append(i)
        Y = X[[S[i] for i in B]]
        ids = ((Y[0] + X @ (Y[1:] - Y[0])) % 3) @ p
        inv = np.empty(n, dtype=int)
        inv[ids] = np.arange(n)
        coeff = X[inv[list(S)]]
        return B, labels, K, coeff

    def equivalent(rep, S, labels, K):
        B, L, R, coeff = rep
        choices = [[j for j, lab in enumerate(labels) if lab == L[b]] for b in B]
        selected = []
        image_set = set(S)
        def walk(i):
            if i == len(B):
                Y = X[[S[j] for j in selected]]
                ids = ((Y[0] + coeff @ (Y[1:] - Y[0])) % 3) @ p
                return set(ids.tolist()) == image_set
            for j in choices[i]:
                if j in selected or any(K[j][a] != R[B[i]][B[k]]
                                        for k, a in enumerate(selected)):
                    continue
                selected.append(j)
                if walk(i + 1):
                    return True
                selected.pop()
            return False
        return walk(0)

    level = [tuple([0] + [3**i for i in range(d)])]
    for h in range(d + 1, 12):
        if h >= 8:
            yield h, level
        if h == 11 or not level:
            break
        buckets = defaultdict(list)
        nxt = []
        for S in level:
            forbidden = set(S) | {neg[add[a][b]] for a, b in combinations(S, 2)}
            for x in range(n):
                if x in forbidden:
                    continue
                Q = tuple(sorted((*S, x)))
                key, labels, K = signature(Q)
                bucket = buckets[key]
                if not any(equivalent(rep, Q, labels, K) for rep in bucket):
                    bucket.append(prepare(Q, labels, K))
                    nxt.append(Q)
        level = nxt

stats = defaultdict(Counter)
hist = defaultdict(Counter)
survivors = []
for d in (3, 4):
    for h, level in cap_levels(d):
        D = 16 - h
        choices = list(combinations(range(h), D))
        all_cases = (1 << len(choices)) - 1
        requires = [sum(1 << j for j, C in enumerate(choices) if i in C)
                    for i in range(h)]
        pairs = list(combinations(range(h), 2))
        fours = list(combinations(range(h), 4))
        for S in level:
            stats[h]["caps"] += 1
            stats[h]["placements"] += len(choices)
            # reach4[x] is a bitset of placements admitting a four-token sum x.
            reach4 = [0] * 81
            for i, j, k, l in fours:
                reach4[add[add[S[i]][S[j]]][add[S[k]][S[l]]]] = all_cases
            for j, k in pairs:
                s = add[S[j]][S[k]]
                reach4[neg[s]] |= requires[j] & requires[k]
                for i in range(h):
                    if i != j and i != k:
                        reach4[sub[s][S[i]]] |= requires[i]
            P = V[list(S)]
            totals = ((P.sum(axis=0) + P[np.array(choices)].sum(axis=1)) % 3) @ powers
            for case, (C, t) in enumerate(zip(choices, totals.tolist())):
                if (reach4[t] >> case) & 1:
                    continue
                stats[h]["twelve_misses"] += 1
                doubled = tuple(S[i] for i in C)
                tokens = (*S, *doubled)
                assert len(tokens) == 16
                s2 = {add[a][b] for a, b in combinations(tokens, 2)}
                s5 = {add[add[add[a][b]][add[c][e]]][f]
                      for a, b, c, e, f in combinations(tokens, 5)}
                s11 = {sub[t][s] for s in s5}
                holes11 = set(range(81)) - s11
                common = sorted(holes11 - s2)
                hist[h][len(holes11), len(common)] += 1
                if common:
                    survivors.append((h, doubled, tuple(x for x in S if x not in doubled),
                                      t, tuple(common)))
        print("dimension, size, cap orbits:", d, h, len(level), flush=True)

for h in sorted(stats):
    print("h =", h, dict(stats[h]), "(#11-holes,#common):", dict(sorted(hist[h].items())))
print("Common-hole placements (h, doubled IDs, single IDs, total, common holes):")
for row in survivors:
    print(row)
print("Total common-hole placements:", len(survivors))
```
