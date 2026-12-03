```python
from math import comb

q = 25
B = [comb(q - 1, i) for i in range(q)]
X = [[(-u-v) % q for v in range(q)] for u in range(q)]
targets = (q, 6*q)
indexed = {L: [0]*7 for L in targets}
profiles = {L: [0]*7 for L in targets}
all_profiles = 0

# Fix opposite edge picks a,b. Each half-cycle has two internal edge
# picks u,v and three forced axis picks. Reversal preserves its histogram.
for a in range(q):
    for b in range(a, q):
        weights, ways = {}, {}
        for u in range(q):
            for v in range(q):
                i, j, k = X[a][u], X[u][v], X[v][b]
                h = u + v + i + j + k
                w = B[u]*B[v]*B[i]*B[j]*B[k]
                weights[h] = weights.get(h, 0) + w
                ways[h] = ways.get(h, 0) + 1
        orientations = 1 if a == b else 2
        all_profiles += orientations * sum(ways.values())**2
        for L in targets:
            for s in range(7):
                t = L - s - a - b
                n = sum(w*weights.get(t-h, 0) for h, w in weights.items())
                m = sum(c*ways.get(t-h, 0) for h, c in ways.items())
                indexed[L][s] += orientations * B[a]*B[b]*comb(6, s)*n
                profiles[L][s] += orientations * m

assert all_profiles == q**6
assert sum(indexed[q]) == 0
assert indexed[6*q][6] >= (q-1)**12
print("q, D, critical length, support:", q, 6*q-5, 12*q-6, 13)
for L in targets:
    print("length", L)
    print("multiplicity profiles by number of zeros:", profiles[L])
    print("indexed counts by number of zeros:", indexed[L])
    print("total indexed count:", sum(indexed[L]))
print("all-ones edge profile alone:", (q-1)**12)
```
