```python
from math import comb
from fractions import Fraction
from functools import cache
from collections import Counter, defaultdict

N = 128
C = [[comb(n, r) for r in range(n + 1)] for n in range(N + 1)]
counts = Counter()
families = defaultdict(list)

def scan(n):
    full = (1 << (n + 1)) - 1
    runs = [((1 << (2*m)) - 1) // 3 for m in range(n + 2)]
    support = []
    for w in range(n + 1):
        row = []
        for h in range(n + 1):
            lo, hi = abs(h-w), min(h+w, 2*n-h-w)
            row.append(runs[(hi-lo)//2 + 1] << lo)
        support.append(row)

    def weights(mask):
        while mask:
            bit = mask & -mask
            yield bit.bit_length() - 1
            mask ^= bit

    def entry(h, w, t):
        q = h+w-t
        z = q//2
        if q % 2 or not (0 <= z <= h and 0 <= w-z <= n-h):
            return 0
        return C[h][z] * C[n-h][w-z]

    @cache
    def transitions(h, w):
        return tuple((h+w-2*z, C[h][z] * C[n-h][w-z])
                     for z in range(max(0, w+h-n), min(h, w)+1))

    K = []
    for s in range(n + 1):
        row = [1, n-2*s]
        for t in range(1, n):
            value, rem = divmod((n-2*s)*row[t] - (n-t+1)*row[t-1], t+1)
            assert rem == 0
            row.append(value)
        K.append(row)
    assert K[0] == C[n]

    for b in range(2, n + 1):
        for a in range(1, b):
            counts["pairs"] += 1
            front = seen = 1
            masks = [front]
            while seen != full:
                nxt = 0
                for h in weights(front):
                    nxt |= support[a][h] | support[b][h]
                front = nxt & ~seen
                if not front:
                    break
                seen |= front
                masks.append(front)
            if seen != full:
                counts["disconnected"] += 1
                continue
            d = len(masks)-1
            if d < 5:
                counts["diameter < 5"] += 1
                continue

            # Cheap first comparison of row sums from L_1 into L_1.
            def into_first(h):
                return sum(entry(h, w, t) for w in (a, b) for t in (a, b))
            if into_first(a) != into_first(b):
                counts["not distance-regular"] += 1
                continue
            L = [list(weights(mask)) for mask in masks]
            layer = {h: i for i, group in enumerate(L) for h in group}

            def layer_row(h):
                row = [0]*(d+1)
                for w in (a, b):
                    for t, multiplicity in transitions(h, w):
                        row[layer[t]] += multiplicity
                return row

            if any(any(layer_row(h) != ref for h in group[1:])
                   for group in L for ref in [layer_row(group[0])]):
                counts["not distance-regular"] += 1
                continue

            counts["distance-regular, diameter >= 5"] += 1
            eig = [row[a] + row[b] for row in K]
            theta = max(eig[1:])
            levels = [s for s in range(1, n+1) if eig[s] == theta]
            k = [sum(C[n][t] for t in group) for group in L]
            def layer_eigenvalues(s):
                return [sum(K[s][t] for t in group) for group in L]
            P = layer_eigenvalues(levels[0])
            assert all(layer_eigenvalues(s) == P for s in levels[1:])
            assert sum(k) == 1 << n and k[1] == eig[0] and P[1] == theta
            assert all(P[i] < k[i] for i in range(1, d+1))

            score = {i: Fraction(i*i*k[i]*(k[1]-P[1]), k[1]*(k[i]-P[i]))
                     for i in range(1, d+1)}
            endpoint = max(score[d-1], score[d])
            for i in range(d//2+1, d-1):
                delta = [i*i*k[i]*(k[j]-P[j]) - j*j*k[j]*(k[i]-P[i])
                         for j in (d-1, d)]
                assert (min(delta) > 0) == (score[i] > endpoint)
                if min(delta) > 0:
                    counts["strict witnesses"] += 1
                    print("HIT", (n, a, b, i), "d", d, "theta1", theta,
                          "levels", levels, "L", L, "k", k, "P", P,
                          "integer margins", delta, flush=True)

            def label(w):
                return str(w) if 2*w <= n else ("n" if w == n else f"n-{n-w}")
            profile = ("i" if all(v == i for i,v in score.items()) else
                       "n*i/(n+1-i)" if all(v == Fraction(n*i,n+1-i)
                                             for i,v in score.items()) else "other")
            winner = tuple(d-i for i in score if score[i] == max(score.values()))
            families[(label(a), label(b), n % 2, profile, winner)].append(n)

for n in range(2, N+1):
    scan(n)

assert counts["pairs"] == comb(N+1, 3)
assert counts["pairs"] == sum(counts[key] for key in
    ("disconnected", "diameter < 5", "not distance-regular", "distance-regular, diameter >= 5"))
print("n <= ", N, "; counts:", dict(counts), "; strict witnesses:", counts["strict witnesses"])
print("family key = (a, b, n mod 2, exact score profile, maximizing offsets d-i)")
for key, ns in sorted(families.items()):
    print(key, "n range", (min(ns), max(ns)), "count", len(ns))
```
