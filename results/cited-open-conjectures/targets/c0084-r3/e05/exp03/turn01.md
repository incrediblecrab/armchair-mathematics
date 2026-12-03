```python
from itertools import permutations
from functools import lru_cache
from collections import Counter, defaultdict

E = (1, 2, 3, 4, 5, 6)
cuts = (0, 2, 4)
pairs = [(p, q) for p in range(6) for q in range(p + 1, 6)]

@lru_cache(160000)
def length(u):
    return sum(abs((u[q] - u[p]) // 6) for p, q in pairs)

def maximal(u):
    return u[0] > u[1] and u[2] > u[3] and u[4] > u[5]

def simple(u, p):
    if p == 5:
        return (u[5] - 6,) + u[1:5] + (u[0] + 6,)
    return u[:p] + (u[p+1], u[p]) + u[p+2:]

@lru_cache(24000)
def deletions(u):
    if u == E:
        return ()
    p = next((p for p in range(5) if u[p] > u[p+1]), 5)
    v = simple(u, p)
    assert length(v) == length(u) - 1
    return (v,) + tuple(simple(a, p) for a in deletions(v))

@lru_cache(48000)
def row_partition(u, i):
    # The prefix values are six downward rays. Their decreasing order,
    # minus i,i-1,..., encodes the rank inequalities at every threshold.
    caps = [a if k <= i else a-6 for k, a in enumerate(u, 1)]
    h = min(caps)
    vals = sorted((b for a in caps for b in range(a, h, -6)), reverse=True)
    assert len(vals) == i-h
    return tuple(b-i+k for k, b in enumerate(vals) if b != i-k)

def contained(a, b):
    return len(a) <= len(b) and all(t <= s for t, s in zip(a, b))

tops = sorted({
    (a[0]+6, b[0], a[1], b[1]-6, a[2]+6, b[2]-6)
    for A, B in [((1,3,5),(2,4,6)), ((2,4,6),(1,3,5))]
    for a in permutations(A) for b in permutations(B) if b[0] < a[1]
})
rows = [[0]*5 for _ in range(8)]
det_hist, cut_hist, losses, top_lengths = Counter(), Counter(), Counter(), Counter()
best = failure = None
best_key = None
exercised_tops = 0

for w in tops:
    L = length(w)
    top_lengths[L] += 1
    assert maximal(w)
    levels = [{w}] + [set() for _ in range(7)]
    up = defaultdict(list)
    for r in range(7):
        for v in levels[r]:
            ds = deletions(v)
            assert len(ds) == len(set(ds)) == L-r
            for u in ds:
                k = L-length(u)
                assert k > r
                if k == r+1:
                    levels[k].add(u)
                if k <= 7:
                    up[u].append(v)
    assert set(up) == set.union(*levels[1:])
    defect = {u: len(up.get(u, ())) - r for r, lev in enumerate(levels) for u in lev}
    assert min(defect.values()) == 0
    above = {}
    top_parts = [row_partition(w, i) for i in cuts]
    @lru_cache(16000)
    def passmask(y):
        return sum(1 << k for k, i in enumerate(cuts)
                   if contained(row_partition(y, i), top_parts[k]))

    def rank_neighbors(x):
        accepted = set()
        exclusive = {}
        # Passing even one row requires each entry of y to be <= B.
        B = max(w) + 6
        for p, q in pairs:
            for h in range(-((B-x[p])//6), (B-x[q])//6 + 1):
                y = list(x)
                y[p], y[q] = x[q]+6*h, x[p]-6*h
                y = tuple(y)
                m = passmask(y)
                if m == 7:
                    accepted.add(y)
                elif m in (3, 5, 6):
                    assert length(y) > length(x)
                    cut = cuts[(7 ^ m).bit_length()-1]
                    exclusive.setdefault(cut, (p+1, q+1+6*h, y))
        return accepted, exclusive

    exercised = False
    for r, lev in enumerate(levels):
        rows[r][0] += len(lev)
        for x in sorted(lev):
            ux = up.get(x, ())
            if defect[x]:
                above[x] = x
            else:
                for v in ux:
                    if length(v) == L-r+1 and v in above:
                        above[x] = above[v]
                        break
            if not maximal(x):
                continue
            rows[r][1] += 1
            if defect[x]:
                continue
            rows[r][2] += 1
            if x not in above:
                continue
            rows[r][3] += 1
            exercised = True
            z = above[x]
            good = sorted(v for v in ux if maximal(v))
            n = sum(defect[v] > 0 for v in good)
            lost = sum(defect[v] > 0 and not maximal(v) for v in ux)
            det_hist[n] += 1
            losses[lost] += 1
            rows[r][4] += (n == 0)
            accepted, ex = rank_neighbors(x)
            assert len(accepted) == L + defect[x]
            assert {y for y in accepted if length(y) > length(x)} == set(ux)
            cut_hist[tuple(sorted(ex))] += 1
            key = (n == 0, len(ex), -n, lost, r)
            if best_key is None or key > best_key:
                cert = dict(w=w, x=x, z=z, lengths=(L,length(x),length(z)),
                            degrees=(L+defect[x], L+defect[z]),
                            literal_max_up=[(v,L+defect[v]) for v in good],
                            nonmax_positive_up=[(v,L+defect[v]) for v in sorted(ux)
                                                if not maximal(v) and defect[v]],
                            exclusive_rejections=ex)
                for v in set(good) | {z}:
                    assert len(rank_neighbors(v)[0]) == L + defect[v]
                best_key, best = key, cert
                if n == 0:
                    failure = cert
    exercised_tops += exercised

print("tops, length histogram, exercised tops:", len(tops), sorted(top_lengths.items()), exercised_tops)
print("corank: all vertices, maximal bottoms, maximal zero, maximal zero with witness, failures")
for r, row in enumerate(rows):
    print(r, *row)
print("total:", *map(sum, zip(*rows)))
print("detector multiplicities:", sorted(det_hist.items()))
print("lost-positive multiplicities:", sorted(losses.items()))
print("exclusive-cut signatures:", sorted(cut_hist.items()))
print("strongest example:", best)
print("counterexample:", failure)
```
