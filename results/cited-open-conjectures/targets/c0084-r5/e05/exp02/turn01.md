```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from time import monotonic

N = 6
E = (1, 2, 3, 4, 5, 6)
PAIRS = tuple(combinations(range(N), 2))
DEPTH = 6

@lru_cache(maxsize=180000)
def length(v):
    return sum(abs((v[j] - v[i]) // N) for i, j in PAIRS)

def blocks(v):
    return int(v[0] > v[1] > v[2]) + 2 * int(v[3] > v[4] > v[5])

def deletions(y):
    # Peel a reduced word from the right. At prefix u and descent s_i,
    # deleting that letter acts on the original y by u s_i u^{-1}.
    u = list(y)
    pos = {a % N: i for i, a in enumerate(y)}
    out = []
    for _ in range(length(y)):
        i = 0
        while i < 5 and u[i] < u[i + 1]:
            i += 1
        j = (i + 1) % N
        wrap = N if j == 0 else 0
        a, b = u[i], u[j] + wrap
        assert a > b
        v = list(y)
        v[pos[a % N]] += b - a
        v[pos[b % N]] += a - b
        out.append(tuple(v))
        u[i], u[j] = b, a - wrap
    assert tuple(u) == E and len(set(out)) == length(y)
    return out

def top(m, mask):
    s = list(E)
    for i in range(3):
        if mask & (1 << i):
            s[i], s[i+3] = s[i+3], s[i]
    return tuple(b + N*m*a for b, a in zip(s, (1, 0, -1, 1, 0, -1)))

totals = Counter()
eligible_hist = Counter()
pattern_hist = Counter()
best = {}

def save(kind, score, sample):
    if kind not in best or score < best[kind][0]:
        best[kind] = (score, sample)

def scan(m, mask):
    w = top(m, mask)
    L = length(w)
    assert L == 16*m + mask.bit_count() and blocks(w) == 3
    up = defaultdict(list)
    layer = {w}
    defect, witness = {}, {}
    counts, hist, patterns = Counter(), Counter(), Counter()
    layers = []
    for h in range(DEPTH + 1):
        layers.append(len(layer))
        following = set()
        for x in sorted(layer):
            assert length(x) == L-h
            U = up.get(x, ())
            q = len(U) - h
            assert q >= 0 and len(U) == len(set(U))
            defect[x] = q
            # Detect positives along cover paths, independently of whether
            # any positive reflection neighbor retains the required descents.
            z = x if q else next((witness[y] for y in U
                                  if length(y) == L-h+1 and witness[y] is not None), None)
            witness[x] = z
            counts["vertices"] += 1
            if blocks(x) == 3:
                counts["bases"] += 1
                if q:
                    counts["positive_bases"] += 1
                else:
                    counts["zero_bases"] += 1
                    if z is not None:
                        counts["decisive"] += 1
                        P = [y for y in U if defect[y] > 0]
                        eligible = sorted(y for y in U if blocks(y) == 3)
                        k = sum(defect[y] > 0 for y in eligible)
                        pm = tuple(sorted(set(map(blocks, P))))
                        hist[k] += 1
                        patterns[pm] += 1
                        both_losses = 1 in pm and 2 in pm
                        counts["both_single_block_masks"] += int(both_losses)
                        counts["rejected_positive_edges"] += sum(blocks(y) != 3 for y in P)
                        if not k:
                            counts["counterexamples"] += 1
                        sample = dict(m=m, mask=mask, w=w, L=L, x=x, lx=length(x),
                                      dx=L+q, z=z, lz=length(z), dz=L+defect[z],
                                      eligible=[(y, length(y), L+defect[y]) for y in eligible],
                                      positive=[(y, blocks(y), L+defect[y]) for y in sorted(P)])
                        save("decisive", (k, -int(both_losses), -len(pm), L, x), sample)
                    elif h == DEPTH:
                        save("regular_zero", (len(U), L, x),
                             dict(w=w, L=L, x=x, lx=length(x), dx=L,
                                  eligible=sorted((y, L+defect[y]) for y in U if blocks(y)==3)))
            if h < DEPTH:
                for v in deletions(x):
                    hv = L - length(v)
                    assert hv > h and (hv-h) % 2 == 1
                    if hv <= DEPTH:
                        up[v].append(x)
                        if hv == h+1:
                            following.add(v)
        layer = following
    assert all(v in defect for v in up)
    totals.update(counts)
    eligible_hist.update(hist)
    pattern_hist.update(patterns)
    print("m,mask,L", (m, mask, L), "layers", layers,
          "bases,zero,decisive,counterexamples",
          tuple(counts[k] for k in ("bases","zero_bases","decisive","counterexamples")),
          "positive eligible histogram", dict(sorted(hist.items())), flush=True)

start = monotonic()
for m in (2, 4):
    for mask in range(8):
        scan(m, mask)
    print("cumulative", dict(totals), "seconds", round(monotonic()-start, 2), flush=True)
print("positive eligible histogram", dict(sorted(eligible_hist.items())))
print("positive block-mask patterns (1=first, 2=second, 3=both)", dict(sorted(pattern_hist.items())))
for name, (_, result) in best.items():
    print(name, result)
```
