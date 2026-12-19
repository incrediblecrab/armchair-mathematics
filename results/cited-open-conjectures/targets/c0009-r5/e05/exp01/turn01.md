```python
from itertools import combinations, islice, product
from collections import defaultdict
from time import monotonic
import numpy as np

start = monotonic()
deadline = start + 250
bits = "000000000001111111111111110000011111111111110000101000000000111111111111111000111111111111100101010000000111111111111101011111111111110010101111111111111100101010000000111111111111000000110111111111000000010111111110000000111111111000100111111111000000011111110000001111111000001111111000011010100001101010001101010011010101101010000000000000000000000"
assert len(bits) == 351 and bits.count("1") == 199
old = dict(zip(combinations(range(27), 2), map(int, bits), strict=True))
keep = [v for v in range(27) if v not in (4, 12, 22)]
edges = list(combinations(range(24), 2))
seed = tuple(old[keep[i], keep[j]] for i, j in edges)
base = np.array(seed, dtype=np.uint8)
bit = [1 << e for e in range(276)]
ALL = (1 << 276) - 1
idx = np.zeros((24, 24), dtype=np.uint16)
for e, (i, j) in enumerate(edges):
    idx[i, j] = idx[j, i] = e

p = (0, 7, 1, 6, 2, 5, 3, 4)
q = tuple(7 - i for i in p)
groups = defaultdict(list)
copies = []
initial = [[], [], []]

def record(s, order, color, kind):
    rows = idx[s[:, order[:-1]], s[:, order[1:]]]
    copies.append((color, rows))
    wrong = (base[rows] != color).sum(axis=1)
    for i in np.flatnonzero(wrong == 0):
        initial[kind].append((tuple(map(int, s[i])), frozenset(map(int, rows[i]))))
    # A copy is forbidden precisely when all its initially wrong edges
    # are flipped and none of its initially correct edges are flipped.
    for row in rows[wrong <= 2].tolist():
        key = tuple(sorted(e for e in row if seed[e] != color))
        groups[key].append(sum(bit[e] for e in row if seed[e] == color))
    return rows

s4 = np.array(list(combinations(range(24), 4)), dtype=np.uint8)
cycles = record(s4, (0, 1, 2, 3, 0), 1, 2)
it = combinations(range(24), 8)
n8 = 0
while batch := list(islice(it, 16384)):
    s = np.array(batch, dtype=np.uint8)
    n8 += len(s)
    record(s, p, 0, 0)
    record(s, q, 0, 1)
assert (n8, len(s4)) == (735471, 10626)
assert list(map(len, initial)) == [1, 1, 0]
(s, f), (t, r) = initial[0][0], initial[1][0]
assert s == t
roots = [(e,) for e in sorted(f & r)] + list(product(sorted(f - r), sorted(r - f)))
assert len(roots) == 13
print("Common support (K24; old labels):", s, tuple(keep[i] for i in s), flush=True)

def certificate(F):
    text = "".join(str(seed[e] ^ int(bool(F & bit[e]))) for e in range(276))
    blue = {edge for edge, ch in zip(edges, text, strict=True) if ch == "1"}
    def isblue(u, v):
        return (min(u, v), max(u, v)) in blue
    counts = [0, 0, 0]
    for v in combinations(range(24), 8):
        for k, order in enumerate((p, q)):
            if not any(isblue(v[i], v[j]) for i, j in zip(order, order[1:])):
                counts[k] += 1
    for i, j, k, l in combinations(range(24), 4):
        counts[2] += all(edge in blue for edge in ((i, j), (j, k), (k, l), (i, l)))
    print("Candidate:", text, "\nIndependent counts:", tuple(counts), flush=True)
    assert counts == [0, 0, 0]

for root in roots:
    c = base.copy()
    c[list(root)] = 1
    hits = int(np.all(c[cycles] == 1, axis=1).sum())
    print("Minimal repair", tuple(edges[e] for e in root), "blue cycles:", hits)
    if hits == 0:
        certificate(sum(bit[e] for e in root))
        raise SystemExit

def extend(F, flipped, pending, e):
    b = bit[e]
    F |= b
    new = [d for d in pending if not d & b]
    new.extend(d for d in groups.get((e,), ()) if not d & F)
    for h in flipped:
        key = (h, e) if h < e else (e, h)
        new.extend(d for d in groups.get(key, ()) if not d & F)
    return F, flipped + (e,), new

def full_conflict(F):
    c = base ^ np.fromiter((bool(F & b) for b in bit), np.uint8, count=276)
    for color, rows in copies:
        matches = np.flatnonzero(np.all(c[rows] == color, axis=1))
        if len(matches):
            return sum(bit[e] for e in rows[matches[0]].tolist() if not F & bit[e])
    return None

nodes = 0
def search(F, flipped, pending, blocked, left):
    global nodes
    nodes += 1
    if monotonic() >= deadline:
        raise TimeoutError
    if not pending:
        d = full_conflict(F)
        if d is None:
            return F
        pending = [d]
    if left == 0:
        return None

    # Disjoint sets of possible repairs require distinct future flips.
    buckets = [[] for _ in range(8)]
    free = ALL ^ blocked
    for d in pending:
        choices = d & free
        if not choices:
            return None
        buckets[choices.bit_count()].append(choices)
    used = packed = 0
    best = next(bucket[0] for bucket in buckets if bucket)
    for bucket in buckets:
        for d in bucket:
            if not d & used:
                used |= d
                packed += 1
                if packed > left:
                    return None
    if packed == left:
        blocked |= ALL ^ used
        for bucket in buckets:
            for d in bucket:
                d &= used
                if not d:
                    return None
                if d.bit_count() < best.bit_count():
                    best = d

    while best:
        b = best & -best
        best ^= b
        e = b.bit_length() - 1
        ans = search(*extend(F, flipped, pending, e), blocked, left - 1)
        if ans is not None:
            return ans
        blocked |= b  # Earlier siblings already cover solutions flipping e.
    return None

states = []
for root in roots:
    state = (0, (), groups[()])
    for e in root:
        state = extend(*state, e)
    states.append(state)

last = 0
try:
    for budget in range(1, 277):
        for state in states:
            remaining = budget - len(state[1])
            if remaining >= 0:
                answer = search(*state, 0, remaining)
                if answer is not None:
                    certificate(answer)
                    raise SystemExit
        last = budget
        print("Fully exhausted:", last, "cumulative nodes:", nodes, flush=True)
except TimeoutError:
    pass
print("Largest fully exhausted total flip budget:", last, flush=True)
```
