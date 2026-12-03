```python
from collections import Counter, defaultdict
from itertools import combinations

L = 16
e = (1, 2, 3, 4)

def step(v, s):
    a, b, c, d = v
    return ((d-4, b, c, a+4), (b, a, c, d),
            (a, c, b, d), (a, b, d, c))[s]

V, index, words, parent = [e], {e: 0}, [""], [None]
for u, v in enumerate(V):
    if len(words[u]) == L:
        continue
    for s in range(4):
        z = step(v, s)
        if z not in index:
            index[z] = len(V)
            V.append(z)
            words.append(words[u] + str(s))
            parent.append((u, s))

N = len(V)
length = list(map(len, words))
bit = [1 << i for i in range(N)]
move = [[index.get(step(v, s), -1) for s in range(4)] for v in V]

def members(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def desc(v):
    return int(v[0] > v[1]) + 2 * int(v[2] > v[3])

def residue_pair(x, y):
    return tuple(i+1 for i in range(4) if V[x][i] != V[y][i])

des = list(map(desc, V))
tops = [i for i in range(N) if des[i] == 3]
maxima = sum(bit[i] for i in tops)
ideal, down, up = [1] + [0]*(N-1), [()] * N, [0]*N

for v in range(1, N):
    p, s = parent[v]
    # Delete the last letter, or delete an earlier one and keep the last.
    down[v] = (p,) + tuple(move[z][s] for z in down[p])
    assert len(set(down[v])) == length[v]
    assert all(0 <= z < v and length[z] < length[v] for z in down[v])
    for z in down[v]:
        up[z] |= bit[v]

    # Subwords may omit or keep the last letter, irrespective of cancellation.
    I = ideal[p]
    for z in members(ideal[p]):
        y = move[z][s]
        assert y >= 0
        I |= bit[y]
    ideal[v] = I

    # Independent downward-edge check: enumerate the actual affine inversions.
    a = V[v]
    bound = (max(a) - min(a)) // 4 + 1
    inverted = set()
    for i, j in combinations(range(4), 2):
        for k in range(-bound, bound+1):
            if (j + 4*k - i) * (a[j] + 4*k - a[i]) < 0:
                z = list(a)
                z[i], z[j] = a[j] + 4*k, a[i] - 4*k
                inverted.add(index[tuple(z)])
    assert inverted == set(down[v])

seed = index[(2, 1, 4, 3)]
direct = [index[(4, 1, 2, 3)], index[(0, 1, 6, 3)]]
assert all(up[seed] & bit[y] for y in direct)
assert list(map(des.__getitem__, direct)) == [1, 2]

def degree(v, w):
    return length[v] + (up[v] & ideal[w]).bit_count()

data = {}
for w in tops:
    P = below_P = 0
    for y in members(ideal[w]):
        d = degree(y, w)
        assert d >= length[w]
        if d > length[w]:
            P |= bit[y]
            below_P |= ideal[y]
    data[w] = P, below_P

totals, hist = defaultdict(Counter), defaultdict(Counter)
seed_direct, best, by_length = Counter(), {}, defaultdict(Counter)

def record(label, x, w, n):
    hist[label][n] += 1
    score = (n, length[w], length[x], w, x)
    if label not in best or score < best[label]:
        best[label] = score

for seed_pass in (True, False):
    mask = bit[seed] if seed_pass else maxima ^ bit[seed]
    for w in tops:
        P, below_P = data[w]
        for x in members(ideal[w] & mask):
            groups = ("all", "seed") if x == seed else ("all",)
            for g in groups:
                totals[g]["comparable"] += 1
            if x == seed:
                status = tuple("absent" if not (ideal[w] & bit[y]) else
                               "positive" if P & bit[y] else "zero" for y in direct)
                seed_direct[(degree(x, w)-length[w], *status)] += 1
            if P & bit[x]:
                continue
            for g in groups:
                totals[g]["zero at bottom"] += 1
            if not (below_P & bit[x]):
                continue
            for g in groups:
                totals[g]["zero with positive witness"] += 1

            detectors = up[x] & P
            n = (detectors & maxima).bit_count()
            by_length[length[w]][n] += 1
            for g in groups:
                record(g, x, w, n)
            if detectors & ~maxima:
                record("some positive neighbor ineligible", x, w, n)

            kept = defaultdict(int)
            for y in members(detectors & ~maxima):
                kept[residue_pair(x, y)] |= des[y]
            split = {ij for ij in kept if kept[ij] == 3}
            if split:
                record("split on any one string", x, w, n)
            if (1, 3) in split:
                record("split on string 1,3", x, w, n)
                if x == seed:
                    record("seed split on string 1,3", x, w, n)
            if x == seed and all(detectors & bit[y] for y in direct):
                record("both named seed moves positive", x, w, n)

print("windows, eligible tops, ambient edges:", N, len(tops), sum(map(len, down)))
print("pair totals:", {g: dict(c) for g, c in totals.items()})
print("zero with witness: histograms by number of positive eligible neighbors")
for g in ("all", "seed", "some positive neighbor ineligible", "split on any one string",
          "split on string 1,3", "seed split on string 1,3", "both named seed moves positive"):
    print(g, dict(sorted(hist[g].items())))
print("seed (bottom defect, t13 status, t35 status):", sorted(seed_direct.items()))
print("by top length (pairs with zero bottom and witness, failures):",
      [(l, sum(c.values()), c[0]) for l, c in sorted(by_length.items())])

cases = defaultdict(list)
for g, (_, _, _, w, x) in best.items():
    cases[w, x].append(g)
for (w, x), labels in cases.items():
    P, _ = data[w]
    pos = up[x] & P
    witness = next(members(pos), None)
    if witness is None:
        witness = next(y for y in members(P) if ideal[y] & bit[x])
    def row(y):
        return V[y], length[y], degree(y, w)
    print("minimum example for", labels)
    print("w, reduced word, ideal size:", row(w), words[w], ideal[w].bit_count())
    print("x, reduced word; witness:", row(x), words[x], row(witness))
    print("ALL eligible upward neighbors (window,length,degree):",
          [row(y) for y in members(up[x] & ideal[w] & maxima)])
    print("positive ineligible upward neighbors (row,right residue pair,J-mask):",
          [(row(y), residue_pair(x,y), des[y]) for y in members(pos & ~maxima)])
```
