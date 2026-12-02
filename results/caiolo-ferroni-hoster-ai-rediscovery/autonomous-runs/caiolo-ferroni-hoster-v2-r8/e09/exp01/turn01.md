```python
from itertools import combinations
from fractions import Fraction
import numpy as np

edges = list(combinations(range(1, 7), 2))
shores = ("12", "13", "145", "146", "156")
def internal(blocks):
    return sum(1 << i for i, (u, v) in enumerate(edges)
               if blocks[u-1] == blocks[v-1])

def partitions(t=(0,)):
    if len(t) == 6:
        yield t
    else:
        for j in range(max(t) + 2):
            yield from partitions(t + (j,))

base = {internal(t): 5-max(t) for t in partitions()}
splits = tuple(internal([str(i) in s for i in range(1, 7)]) for s in shores)
assert len(base) == 203 and all(base[h] == 4 for h in splits)
bundles = [m for m in range(32) if m.bit_count() >= 2]

def extend(flats, hyperplanes, m, p):
    top = p - 1
    chosen = [h for i, h in enumerate(hyperplanes) if m & (1 << i)]
    assert flats[top] == 5 and all(flats[h] == 4 for h in chosen)
    assert all(flats[h & g] == 2 for h, g in combinations(chosen, 2))
    cut = {top, *chosen}
    new = {}
    for f, r in flats.items():
        if f in cut:
            new[f | p] = r
        else:
            new[f] = r
            # F+p is a second flat iff no old cover of F belongs to the cut.
            if r < 3 or (r == 3 and not any((f & h) == f for h in chosen)):
                new[f | p] = r + 1
    return new, tuple(h | p if h in cut else h for h in hyperplanes)

def compute(flats):
    L = [np.array([f for f, k in flats.items() if k == r], dtype=np.int64)
         for r in range(6)]
    inc = {(i,j): ((L[j][:, None] & L[i]) == L[i]).astype(np.int64)
           for j in range(1, 6) for i in range(j)}

    # chains[j] counts flags ending at each rank-j flat by their lower rank mask.
    alpha = [1]
    chains = {}
    for j in range(1, 5):
        v = np.ones((len(L[j]), 1 << (j-1)), dtype=np.int64)
        for i in range(1, j):
            v[:, (1 << (i-1)):(1 << i)] = inc[i,j] @ chains[i]
        chains[j] = v
        alpha.extend(map(int, v.sum(axis=0)))
    beta = alpha.copy()
    for bit in (1, 2, 4, 8):
        for m in range(16):
            if m & bit:
                beta[m] -= beta[m ^ bit]
    a, b, c = beta[15], sum(beta[15 ^ bit] for bit in (1, 2, 4)), beta[10]

    # Independent polynomial computation: solve the top column of Q H* = C
    # directly on the individual flats, without using any flag counts.
    H = {}
    for i in range(5, -1, -1):
        v = np.zeros((len(L[i]), 6-i), dtype=np.int64)
        v[:, 5-i] = (-1)**(5-i)
        for j in range(i+1, 6):
            w = ((-1)**(j-i)) * (inc[i,j].T @ H[j])
            for k in range(j-i+1):
                v[:, k:k+w.shape[1]] -= w
        H[i] = v
    h = tuple(map(int, H[0][0]))
    assert h == (a, 4*a+b, 6*a+2*b+c, 4*a+b, a, 0)
    return (a,b,c), h[:-1], tuple(alpha), tuple(map(len, L))

rows = []
def search(ms, flats, hs):
    g, h, flags, sizes = compute(flats)
    a, b, c = g
    assert min(g) >= 0
    rows.append(dict(ms=ms, g=g, h=h, flags=flags, sizes=sizes,
                     ratio=Fraction(b*b, a*c) if a*c else None,
                     D=b*b-4*a*c, cut=a-b+c))
    if len(ms) < 3:
        for m in bundles:
            if (not ms or m > ms[-1]) and all((m & n).bit_count() <= 1 for n in ms):
                new, newhs = extend(flats, hs, m, 1 << (15+len(ms)))
                search(ms+(m,), new, newhs)

search((), base, splits)
assert rows[0]["h"] == (120, 1440, 3000, 1440, 120)
expected = {ms for k in range(4) for ms in combinations(bundles, k)
            if all((m & n).bit_count() <= 1 for m,n in combinations(ms, 2))}
assert len(rows) == len(expected) and {r["ms"] for r in rows} == expected

for k in range(4):
    layer = [r for r in rows if len(r["ms"]) == k]
    ratios = [r["ratio"] for r in layer if r["ratio"] is not None]
    print("bundles", k, "systems", len(layer), "distinct Gamma", len({r["g"] for r in layer}),
          "positive ac", len(ratios), "ratio range", str(min(ratios)), str(max(ratios)),
          "min D", min(r["D"] for r in layer), "max Gamma(-1)", max(r["cut"] for r in layer))
    best = [r for r in layer if r["ratio"] == min(ratios)]
    print("  minimizers", len(best), "first (bundle masks, Gamma, D):",
          best[0]["ms"], best[0]["g"], best[0]["D"])

best_ratio = min(r["ratio"] for r in rows if r["ratio"] is not None)
best = [r for r in rows if r["ratio"] == best_ratio]
print("global minimizing systems:", [r["ms"] for r in best])
print("representative:", best[0])
print("shores per bundle:", [tuple(s for i,s in enumerate(shores) if m & (1 << i))
                             for m in best[0]["ms"]])
print("negative discriminants:", sum(r["D"] < 0 for r in rows))
```
