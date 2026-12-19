```python
from collections import Counter, defaultdict
from functools import cache
from itertools import permutations

S = range(5)
E = (1, 1, 1, 1, 1)

# p records the simple-coroot pairings of v^{-1} rho, with <alpha_i^vee,rho>=1.
# Thus step(p,i) represents v s_i, and p[i]<0 is exactly a right descent.
@cache
def step(p, i):
    h = p[i]
    a = list(p)
    a[i] = -h
    a[(i+2) % 5] += 2*h
    a[(i-2) % 5] += 2*h
    return tuple(a)

@cache
def word(p):
    if p == E:
        return ()
    i = next(i for i in S if p[i] < 0)
    return word(step(p, i)) + (i,)

@cache
def value(a):
    return step(value(a[:-1]), a[-1]) if a else E

@cache
def maxj(p):
    for i in (0, 1):
        if p[i] > 0:
            p = step(p, i)
    return p

def interval(p):
    D = {E}
    for i in word(p):
        D |= {step(v, i) for v in D}
    return D

@cache
def down(p):
    a = word(p)
    D = tuple(value(a[:i] + a[i+1:]) for i in range(len(a)))
    assert len(set(D)) == len(a) and all(len(word(v)) < len(a) for v in D)
    return D

@cache
def parity(p):
    k = 0
    for i in word(p):
        k ^= 1 << i
    return k

# Independent right-angled word test; the first noncommuting letter blocks
# cancellation unless it is the very generator being appended.
def square_is_identity(y, x):
    g = word(y) + word(x)[::-1]
    a = []
    for i in g + g:
        k = len(a) - 1
        while k >= 0 and (a[k] - i) % 5 in (1, 4):
            k -= 1
        if k >= 0 and a[k] == i:
            a.pop(k)
        else:
            a.append(i)
    return not a

def fmt(a):
    return ''.join(map(str, a)) or 'e'

cox = {}
for a in permutations(S):
    cox.setdefault(value(a), a)
tops = {}
for c in cox.values():
    for d in cox.values():
        tops.setdefault(maxj(value(c+d)), (c, d))
full = sorted((p for p in tops if len(set(word(p))) == 5),
              key=lambda p: (len(word(p)), word(p)))
print("distinct c, distinct tops before support filter, full-support tops:",
      len(cox), len(tops), len(full), flush=True)

stats = Counter()
bylength = defaultdict(Counter)
parhist, dethist = Counter(), Counter()
examples = {}

for w in full:
    L = len(word(w))
    V = sorted(interval(w), key=lambda p: (len(word(p)), word(p)))
    M = [v for v in V if maxj(v) == v]
    assert len(V) == 4*len(M) and maxj(w) == w
    up = {v: [] for v in V}
    for y in V:
        for x in down(y):
            up[x].append(y)
    deg = {v: len(word(v)) + len(up[v]) for v in V}
    assert min(deg.values()) == L and all(deg[v] == deg[maxj(v)] for v in V)

    positive = [v for v in M if deg[v] > L]
    # Bit 0 tracks ANY positive witness in the full interval. Remaining
    # bits separately identify every positive maximal representative above v.
    above = {v: int(deg[v] > L) for v in V}
    bypar = [0]*32
    for j, v in enumerate(positive, 1):
        above[v] |= 1 << j
        bypar[parity(v)] |= 1 << j
    for y in reversed(V):
        if above[y]:
            for x in down(y):
                if len(word(x)) + 1 == len(word(y)):
                    above[x] |= above[y]

    row = Counter(tops=1, full_vertices=len(V), maximal_pairs=len(M),
                  zero_starts=sum(deg[v] == L for v in M),
                  tops_with_positive=int(bool(positive)))
    for x in M:
        if deg[x] != L or not above[x] & 1:
            continue
        row["decisive"] += 1
        candidates = 0
        for i in S:
            candidates |= bypar[parity(x) ^ (1 << i)]
        candidates &= above[x]
        npar = candidates.bit_count()
        eligible = [y for y in up[x] if maxj(y) == y]
        detectors = {y for y in eligible if deg[y] > L}
        confirmed = set()
        while candidates:
            bit = candidates & -candidates
            y = positive[bit.bit_length()-2]
            if square_is_identity(y, x):
                confirmed.add(y)
            candidates ^= bit
        assert confirmed == detectors
        parhist[npar] += 1
        dethist[len(detectors)] += 1
        row["parity_candidates"] += npar
        row["actual_detectors"] += len(detectors)
        row["no_parity_candidate"] += int(npar == 0)
        row["no_detector"] += int(not detectors)
        row["some_false_parity_candidate"] += int(npar > len(detectors))
        onlylong = bool(detectors) and all(len(word(y)) > len(word(x))+1 for y in detectors)
        row["noncover_only"] += int(onlylong)
        kind = ("parity failure" if not npar else "adjacency failure" if not detectors
                else "noncover-only rescue" if onlylong else "detected")
        key = (len(detectors), L, len(eligible), len(word(x)), word(x), word(w))
        if kind not in examples or key < examples[kind][0]:
            witnesses = [v for j, v in enumerate(positive, 1) if above[x] & (1 << j)]
            if not witnesses:
                witnesses = [v for v in V if deg[v] > L and x in interval(v)]
            z = min(witnesses, key=lambda v: (v in detectors, len(word(v)), word(v)))
            c, d = tops[w]
            examples[kind] = key, dict(c=fmt(c), d=fmt(d), w=fmt(word(w)),
                L=L, interval_size=len(V), x=fmt(word(x)), degree_x=deg[x],
                z=fmt(word(z)), degree_z=deg[z], parity_candidates=npar,
                eligible=[(fmt(word(y)), deg[y]) for y in eligible])
    stats.update(row)
    bylength[L].update(row)

print("totals", dict(stats))
print("L : tops, maximal pairs, zero starts, decisive, parity failures, adjacency failures")
for L, r in sorted(bylength.items()):
    print(L, *(r[k] for k in ("tops", "maximal_pairs", "zero_starts", "decisive",
                               "no_parity_candidate", "no_detector")))
print("parity-one positive maximal vertices above x : decisive starts", sorted(parhist.items()))
print("actual positive maximal neighbors : decisive starts", sorted(dethist.items()))
for kind, (_, example) in examples.items():
    print(kind, example)
```
