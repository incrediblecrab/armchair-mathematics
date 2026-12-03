```python
from collections import Counter
from functools import reduce
from operator import or_
from random import Random

def hall_data(m):
    full = (1 << m) - 1
    down = [1] * (full + 1)
    planes = [0] * m.bit_length()
    valid = 0
    for s in range(1, full + 1):
        b = s & -s
        t = down[s ^ b]
        down[s] = t | (t << b)
        slack = m - s.bit_count() - 2
        if slack >= 0:
            z = 1 << s
            valid |= z
            for h in range(len(planes)):
                if slack >> h & 1:
                    planes[h] |= z
    contains = [valid & ~down[full ^ (1 << i)] for i in range(m)]
    return full, down, planes, valid, contains

def minimize(m, order, data):
    full, down, initial, valid, contains = data
    rows, cols = [full] * m, [full] * m
    planes = initial.copy()
    tight = valid & ~reduce(or_, planes)
    for i, j in order:
        if rows[i].bit_count() == 3 or cols[j].bit_count() == 3:
            continue
        post = cols[j] ^ (1 << i)
        # Exactly these row sets lose j from their neighborhood.
        lost = contains[i] & down[full ^ post]
        if lost & tight:
            continue
        rows[i] ^= 1 << j
        cols[j] = post
        borrow = lost
        for h, p in enumerate(planes):
            if not borrow:
                break
            planes[h] = p ^ borrow
            borrow &= ~p
        assert not borrow
        tight = valid & ~reduce(or_, planes)
    return rows, cols

def match(rows):
    owner = [-1] * len(rows)
    def aug(i):
        nonlocal seen
        choices = rows[i] & ~seen
        while choices:
            b = choices & -choices
            choices ^= b
            if seen & b:
                continue
            seen |= b
            j = b.bit_length() - 1
            if owner[j] < 0 or aug(owner[j]):
                owner[j] = i
                return True
        return False
    for i in range(len(rows)):
        seen = 0
        aug(i)
    return sum(i >= 0 for i in owner)

def direct_hall(rows, k):
    n = len(rows)
    unions = [0] * (1 << n)
    for s in range(1, 1 << n):
        b = s & -s
        t = unions[s ^ b] | rows[b.bit_length() - 1]
        unions[s] = t
        size = s.bit_count()
        if size <= n - k and t.bit_count() < size + k:
            return False
    return True

def audit(rows):
    assert direct_hall(rows, 2)
    for i, mask in enumerate(rows):
        while mask:
            b = mask & -mask
            mask ^= b
            trial = rows.copy()
            trial[i] ^= b
            assert not direct_hall(trial, 2)

def edge_order(m, rng, mode):
    edges = [(i, j) for i in range(m) for j in range(m)]
    rng.shuffle(edges)
    if mode == 0:
        return edges
    a = rng.randrange(3, m - 3)
    b = min(m - 3, max(3, m - 1 + rng.randrange(3) - a))
    if mode == 1:
        # Keep high-low incidences late; vary the priority of high-high.
        hh = rng.choice([0, 1, 2])
        edges.sort(key=lambda e: (hh if e[0] < a else 0)
                   if (e[0] < a) == (e[1] < b) else 1)
        return edges
    # Protect three incidences at each designated low vertex. Some
    # protected incidences form a matching between the two low classes.
    t = rng.randint(2, min(m - a, m - b, 5))
    pairs = list(zip(rng.sample(range(a, m), t), rng.sample(range(b, m), t)))
    keep = set(pairs)
    for i in range(a, m):
        for j in rng.sample(range(b), 3 - int(any(u == i for u, v in pairs))):
            keep.add((i, j))
    for j in range(b, m):
        for i in rng.sample(range(a), 3 - int(any(v == j for u, v in pairs))):
            keep.add((i, j))
    edges.sort(key=lambda e: 2 if e in keep else int(e[0] < a and e[1] < b))
    return edges

for m in (10, 11):
    data = hall_data(m)
    hist = [Counter() for _ in range(3)]
    cover_pass = [0] * 3
    best, examples, hits = -1, [], []
    for trial in range(24000):
        mode = trial % 3
        seed = 1000000 * m + trial
        rows, cols = minimize(m, edge_order(m, Random(seed), mode), data)
        highcols = sum(1 << j for j, c in enumerate(cols) if c.bit_count() > 3)
        high = highcols.bit_count() + sum(r.bit_count() > 3 for r in rows)
        cover_pass[mode] += high >= m - 1
        allowed = [r if r.bit_count() > 3 else r & highcols for r in rows]
        nu = match(allowed)
        hist[mode][nu] += 1
        assert nu <= min(high, m - 1)
        if trial < 3 or nu > best or nu == m - 1:
            audit(rows)
        if nu > best:
            best, examples = nu, []
        if nu == best and len(examples) < 3:
            examples.append((trial, high, rows))
        if nu == m - 1:
            hits.append((trial, high, rows))
            if len(hits) == 2:
                break
    print("m", m, "trials", trial + 1, "cover_pass_by_mode", cover_pass)
    print("matching_hist_by_mode", [dict(sorted(h.items())) for h in hist])
    print("best", best, "first_examples_(trial,high,row_masks)", examples)
    print("deficiency_one", hits, flush=True)
```
