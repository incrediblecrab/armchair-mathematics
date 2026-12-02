```python
from functools import cache
from collections import Counter, defaultdict
from hashlib import sha256
from tempfile import NamedTemporaryFile
import numpy as np

n = 13
full = (1 << n) - 1
target = 16797
chords = [(a, b) for a in range(n) for b in range(a + 1, n)
          if 1 < b - a < n - 1]
ci = {e: i for i, e in enumerate(chords)}
bit = {e: 1 << i for e, i in ci.items()}

def support(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

@cache
def triang(a, b):
    if b - a < 2:
        return (0,)
    return tuple(l | r | bit.get((a, k), 0) | bit.get((k, b), 0)
                 for k in range(a + 1, b)
                 for l in triang(a, k) for r in triang(k, b))

def perm(f):
    return [bit[tuple(sorted((f(a), f(b))))] for a, b in chords]

def image(x, p):
    return sum(p[i] for i in support(x))

rot = perm(lambda a: (a + 1) % n)
ref = perm(lambda a: -a % n)
ts = sorted(triang(0, n - 1))
assert len(ts) == len(set(ts)) == 58786 and all(x.bit_count() == 10 for x in ts)
loc, reps, orbits = {}, [], []
for x in ts:
    if x in loc:
        continue
    o = len(reps)
    reps.append(x)
    row = []
    y = x
    for j in range(n):
        assert y not in loc
        row.append(y)
        loc[y] = o
        y = image(y, rot)
    assert y == x
    orbits.append(row)
N = len(reps)
assert N == 4522 and set(loc) == set(ts)
mirror = [loc[image(x, ref)] for x in reps]

# hit[c,o] marks the rotations in orbit o containing chord c.
hit = np.zeros((len(chords), N), dtype=np.uint16)
internal = np.zeros(N, dtype=np.uint16)
for o, row in enumerate(orbits):
    h = [0] * len(chords)
    for j, t in enumerate(row):
        for c in support(t):
            h[c] |= 1 << j
    hit[:, o] = h
    internal[o] = sum(1 << j for j, t in enumerate(row) if t & row[0])
earbits = sum(bit[a,b] for a,b in chords if min(b-a, n-b+a) == 2)
q = np.array([(x & earbits).bit_count() for x in reps], dtype=np.uint8)
assert all(int(x).bit_count() == int(v) for x, v in zip(hit[ci[0,2]], q))
assert int(q.sum()) == target - 1

def rol(x, j):
    return ((x << j) | (x >> (n - j))) & full

R = np.array([[rol(x, j) for x in range(full + 1)] for j in range(n)],
             dtype=np.uint16)
canon = R.min(axis=0)
masks = sorted(set(map(int, canon)), key=lambda m: (m.bit_count(), m))
index = {x: i for i, x in enumerate(masks)}
ids = np.array([index[int(x)] for x in canon], dtype=np.uint16)
pos = [list(support(m)) for m in masks]
sz = np.array(list(map(len, pos)), dtype=np.uint8)
kids = [sorted({int(ids[m ^ (1 << j)]) for j in js}) for m, js in zip(masks, pos)]
mi = [int(ids[sum(1 << (-j % n) for j in js)]) for js in pos]
req = np.array([sum(1 << d for d in {(a-b) % n for a in js for b in js})
                for js in pos], dtype=np.uint16)
clique = (req[:, None] & internal[None, :]) == req[:, None]
seed = clique & (sz[:, None] == q[None, :] + 1)
alive = seed.copy()
cols = np.arange(N)
chidx = np.array([list(support(x)) for x in reps], dtype=np.intp)
groups = defaultdict(list)
for i_, o_ in zip(*np.nonzero(seed)):
    i, o = int(i_), int(o_)
    if (o, i) <= (mirror[o], mi[i]):
        groups[o].append(i)
def multiplicity(o, i):
    return n if (o, i) == (mirror[o], mi[i]) else 2*n
labelled = n * int(alive.sum())
numrep = sum(map(len, groups.values()))
assert labelled == sum(multiplicity(o,i) for o in groups for i in groups[o])
print("orbits, quota histogram, star:", N, sorted(Counter(map(int,q)).items()), int(q.sum()))
print("initial seeds labelled, dihedral:", labelled, numrep, flush=True)

def capacities():
    # cap[i,o] is the largest still-allowed subset of necklace i in orbit o.
    cap = np.zeros((len(masks), N), dtype=np.uint8)
    for i in range(1, len(masks)):
        k = len(pos[i])
        below = cap[kids[i]]
        legal = clique[i] & (~seed[i] | alive[i]) & (below.min(axis=0) == k-1)
        cap[i] = np.where(legal, k, below.max(axis=0))
    return cap

trace = sha256()
rnd = 0
while True:
    cap = capacities()
    uncond = int(cap[index[full]].sum())
    if not numrep:
        assert uncond == target - 1
        print("final unconditional bound:", uncond)
        print("exact maximum:", uncond, "trace SHA-256:", trace.hexdigest())
        break
    rnd += 1
    nxt = alive.copy()
    survivors = kept = tested = 0
    peak = -1
    top = []
    for o in sorted(groups):
        todo = [i for i in groups[o] if alive[i,o]]
        if not todo:
            continue
        base = np.bitwise_or.reduce(hit[chidx[o]], axis=0)
        assert base[o] == internal[o]
        shifts = R[:, base]
        for i in todo:
            common = np.bitwise_and.reduce(shifts[pos[i]], axis=0)
            bound = int(cap[ids[common], cols].sum())
            trace.update(f"{rnd} {reps[o]:x} {masks[i]:x} {bound}\n".encode("ascii"))
            tested += 1
            if bound > peak:
                peak = bound
                top = [(hex(reps[o]), hex(masks[i]))]
            elif bound == peak and len(top) < 3:
                top.append((hex(reps[o]), hex(masks[i])))
            if bound < target:
                nxt[i,o] = nxt[mi[i],mirror[o]] = False
            else:
                kept += 1
                survivors += multiplicity(o,i)
    assert tested == numrep and survivors == n * int(nxt.sum())
    print("round, unconditional, max seed bound, surviving labelled, surviving dihedral:",
          rnd, uncond, peak, survivors, kept, "peak examples:", top, flush=True)
    if kept == numrep:
        with NamedTemporaryFile(prefix="kalai13-quota-", suffix=".npz", delete=False) as f:
            np.savez_compressed(f, cap=cap, ids=ids, masks=masks, hit=hit, chidx=chidx,
                                reps=[hex(x) for x in reps], mirror=mirror, mi=mi,
                                alive=alive, q=q, seed=seed, internal=internal)
            print("fixed point; branch inputs:", f.name)
        print("trace SHA-256:", trace.hexdigest())
        break
    alive, numrep = nxt, kept
```
