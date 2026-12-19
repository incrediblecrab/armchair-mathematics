```python
from collections import Counter
from functools import cache

A = "012"
N = 14
levels = [[""]]
for n in range(1, N + 1):
    levels.append([v + c for v in levels[-1] for c in A if not v.endswith(c)])
words = [v for level in levels for v in level]
idx = {v: i for i, v in enumerate(words)}
rank = list(map(len, words))
size = len(words)

# Strong exchange: delete the center, then cancel outwards to normal form.
cover, longer = [], []
for v in words:
    c, h = [], []
    for i in range(len(v)):
        a, b = i, i + 1
        while a and b < len(v) and v[a - 1] == v[b]:
            a -= 1
            b += 1
        (c if b - a == 1 else h).append(idx[v[:a] + v[b:]])
    assert len(set(c + h)) == len(v)
    cover.append(tuple(c))
    longer.append(tuple(h))

@cache
def two_below(z):
    return tuple({x for y in cover[z] for x in cover[y]})

def normalize(v):
    ren = dict(zip(dict.fromkeys(v), A))
    return "".join(ren[c] for c in v)

def ideal(w):
    # Enumerate each reduced subsequence once, using its leftmost embedding.
    steps = [[(c, j + 1) for c in A if (j := w.find(c, i)) >= 0]
             for i in range(len(w) + 1)]
    out = []
    def visit(v, i):
        out.append(idx[v])
        for c, j in steps[i]:
            if not v.endswith(c):
                visit(v + c, j)
    visit("", 0)
    return out

def is_reflection_pair(v, u):
    # Independently test whether v*u^{-1} is conjugate to a generator.
    i, j = len(v), len(u)
    while i and j and v[i - 1] == u[j - 1]:
        i -= 1
        j -= 1
    r = v[:i] + u[:j][::-1]
    return len(r) % 2 == 1 and r == r[::-1]

def subseq(v, w):
    it = iter(w)
    return all(c in it for c in v)

pair_hist, triple_hist = Counter(), Counter()
samples = {}
totals = Counter()

def scan(w, row):
    n = len(w)
    I = ideal(w)
    C, H = [0] * size, [0] * size
    for y in I:
        for x in cover[y]:
            C[x] += 1
        for x in longer[y]:
            H[x] += 1
    d = {x: rank[x] + C[x] + H[x] for x in I}
    assert min(d.values()) >= n and d[idx[w]] == n
    if len(set(w)) <= 2:
        assert all(k == n for k in d.values())
    if n <= 6:
        assert set(I) == {idx[u] for lev in levels[:n+1] for u in lev if subseq(u, w)}
        for x in I:
            assert d[x] == sum(is_reflection_pair(words[y], words[x]) for y in I)

    positive = [y for y in I if d[y] > n]
    selected = [z for z in positive if C[z] <= n - rank[z]]
    multiplicity, example_z = Counter(), {}
    active_z = 0
    for z in selected:
        active = False
        for x in two_below(z):
            if d[x] == n:
                active = True
                multiplicity[x] += 1
                example_z[x] = min(z, example_z.get(x, z))
        active_z += active

    row.update(tops=1, vertices=len(I), positive=len(positive),
               selected_z=len(selected), active_z=active_z,
               pairs=len(multiplicity), triples=sum(multiplicity.values()))
    if not multiplicity:
        return
    pc, ph = Counter(), Counter()
    for y in positive:
        pc.update(cover[y])
        ph.update(longer[y])
    for x, m in multiplicity.items():
        key = pc[x], ph[x]
        pair_hist[key] += 1
        triple_hist[key] += m
        if key == (0, 0):
            row["miss_pairs"] += 1
        tag = ("witness" if key == (0, 0) else
               "long_only" if not key[0] else
               "cover_only" if not key[1] else "both")
        if tag in samples:
            continue
        z = example_z[x]
        star = sorted(y for y in I if rank[y] > rank[x]
                      and is_reflection_pair(words[y], words[x]))
        assert len(star) == n - rank[x]
        assert (sum(d[y] > n and rank[y] == rank[x] + 1 for y in star),
                sum(d[y] > n and rank[y] > rank[x] + 1 for y in star)) == key
        for u in [x, z, *star]:
            assert d[u] == sum(is_reflection_pair(words[v], words[u]) for v in I)
        assert subseq(words[x], words[z]) and rank[z] == rank[x] + 2
        samples[tag] = dict(w=w, x=words[x] or "e", z=words[z], degrees=(d[idx[w]], d[x], d[z]),
                            z_up_cover_long=(C[z], H[z]), detector_bin=key,
                            x_up_star_word_degree=[(words[y], d[y]) for y in star])

cols = "tops vertices positive selected_z active_z pairs triples miss_pairs".split()
print("length", *cols, flush=True)
for n in range(1, N + 1):
    row = Counter()
    for w in levels[n]:
        if w == w[::-1] or w != normalize(w) or w > normalize(w[::-1]):
            continue
        scan(w, row)
    totals.update(row)
    print(n, *(row[k] for k in cols), flush=True)
print("TOTAL", *(totals[k] for k in cols))
print("bins: (positive covers, positive longer neighbors), distinct (w,x), (w,x,z)")
for key in sorted(pair_hist.keys() | {(0, 0)}):
    print(key, pair_hist[key], triple_hist[key])
for tag, sample in samples.items():
    print(tag, sample)
```
