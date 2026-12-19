```python
from itertools import combinations, permutations
from collections import Counter

# Seek a short, replayable exclusion certificate for all 4,368 doubled
# Boolean cores: eight doubled sites, with the four non-rectangle sites
# furnishing the same eight indexed filler terms in every selection.
V = tuple(range(16))
P = [tuple((v >> i) & 1 for i in range(4)) for v in V]
def mask(S):
    return sum(1 << v for v in S)

def trade(S):
    for Q in combinations(S, 4):
        a = Q[0]
        F = sorted(set(S) - set(Q))
        t = tuple((sum(P[v][i] for v in Q) + 2*sum(P[v][i] for v in F)) % 3
                  for i in range(4))
        for b in Q[1:]:
            w = tuple((P[b][i] - P[a][i]) % 3 for i in range(4))
            for c, d in permutations(set(Q) - {a,b}):
                if any((P[d][i] - P[c][i]) % 3 != w[i] for i in range(4)):
                    continue
                for r in (0,1):
                    if all((t[i] + (r-2)*w[i]) % 3 == 0 for i in range(4)):
                        return (a,b,c,d), F, r, t

# The trade is invariant under Boolean coordinate flips and permutations:
# t has total multiplicity 12, so translations vanish in F_3.
maps = []
for pi in permutations(range(4)):
    perm = [sum(P[v][pi[i]] << i for i in range(4)) for v in V]
    for flip in V:
        maps.append([1 << (x ^ flip) for x in perm])

cores = {mask(S): i for i,S in enumerate(combinations(V,11))}
allcores = (1 << len(cores)) - 1
seen, candidates = set(), []
for S in combinations(V,8):
    if mask(S) in seen:
        continue
    orbit = {sum(m[v] for v in S) for m in maps}
    seen.update(orbit)
    cert = trade(S)
    if cert is None:
        continue
    hits = Counter()
    for M in sorted(orbit):
        outside = [v for v in V if not (M >> v) & 1]
        for extra in combinations(outside,3):
            hits[cores[M | mask(extra)]] += 1
    coverage = sum(1 << i for i in hits)
    candidates.append((S, cert, coverage, len(orbit), hits))
assert len(seen) == 12870
candidates.sort(key=lambda c:(-c[2].bit_count(), c[0]))
print("eight-site trade orbits:", len(candidates))
print("one-orbit maximum coverage:", candidates[0][2].bit_count(), "/", len(cores))
print("number of single orbits covering every core:",
      sum(c[2] == allcores for c in candidates))
todo = allcores
choice = []
while todo:
    best = max(candidates, key=lambda c:(c[2] & todo).bit_count())
    assert best[2] & todo
    choice.append(best)
    todo &= ~best[2]
    print("sites; oriented parallel pairs, filler, r, t; orbit size; cores left:",
          best[0], best[1], best[3], todo.bit_count())

# Verify the six indexed masks of each output template, without imposing
# identical lifts at a doubled site. Each index's aggregate multiplicity
# is divisible by three; the sum of the six divided carries is nonzero.
for S, (Q,F,r,t), *_ in choice:
    a,b,c,d = Q
    rows = []
    for x in range(3):
        y = (r-x) % 3
        counts = {a:2-x, b:x, c:2-y, d:y, **dict.fromkeys(F,2)}
        for twin in range(2):
            rows.append({(v,(j+twin)%2) for v in S for j in range(counts[v])})
    assert all(len(J) == 12 for J in rows)
    copies = Counter(i for J in rows for i in J)
    assert all(z % 3 == 0 for z in copies.values())
    sums = [tuple(sum(P[v][i] for v,j in J) for i in range(4)) for J in rows]
    assert all(z % 3 == 0 for row in sums for z in row)
    obstruction = tuple(sum(row[i]//3 for row in sums) % 3 for i in range(4))
    assert obstruction == tuple(2*z % 3 for z in t) and any(obstruction)
    print("template", S, "six-mask obstruction:", obstruction)
print("template occurrences per labelled core (occurrences: number of cores):",
      sorted(Counter(sum(c[4][i] for c in choice) for i in cores.values()).items()))
```
