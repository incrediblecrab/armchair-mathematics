```python
from collections import Counter
import numpy as np

# Determine the actual maximum cop number among the P7-free masks:
# do any of the 52 masks with domination number four really need four cops?
V = range(42)
U = (1 << 42) - 1
FULL = np.uint64(U)
inner = ((1,4,5,16,17,20), (2,8,10,11,13,19), (3,6,9,12,15,18), (7,14))
cross = ((2,8,11), (3,6,12), (5,17,20), (7,), (9,15,18), (10,13,19))

def diffs(groups, mask, fixed=()):
    return set(fixed).union(*(g for j,g in enumerate(groups) if mask >> j & 1))

def rows(ds, sign, offset):
    return [sum(1 << (offset + (i+sign*d)%21) for d in ds) for i in range(21)]

same = [rows(diffs(inner, m), 1, 0) for m in range(16)]
between = []
for m in range(64):
    ds = diffs(cross, m, (0,1,4,14,16))
    between.append((rows(ds,-1,21), rows(ds,1,0)))

def graph(m):
    p, l = same[m & 15], same[(m >> 4) & 15]
    a, b = between[m >> 8]
    return [x|y for x,y in zip(p,a)] + [(x<<21)|y for x,y in zip(l,b)]

second_reps = sum(1 << x for x in V if x%21 == min(h*x%21 for h in (1,4,16)))

def has_path(A):
    def dfs(v, free, need):
        moves = A[v] & free
        if need == 1:
            return bool(moves)
        free &= ~A[v]
        while moves:
            b = moves & -moves
            moves ^= b
            if dfs(b.bit_length()-1, free, need-1):
                return True
        return False

    for r in (0,21):
        seconds = A[r] & second_reps
        free = U ^ (A[r] | (1 << r))
        while seconds:
            b = seconds & -seconds
            seconds ^= b
            if dfs(b.bit_length()-1, free, 5):
                return True
    return False

def game(h, moves, k):
    immediate = np.zeros((42,)*k, dtype=np.uint64)
    for axis in range(k):
        dims = [1]*k
        dims[axis] = 42
        immediate |= h.reshape(dims)
    win = immediate
    t = 1
    while True:
        starts = np.flatnonzero(win == FULL)
        if starts.size:
            return tuple(map(int, np.unravel_index(starts[0], win.shape))), t
        good = np.zeros_like(win)
        for r in V:
            good |= ((win & h[r]) == h[r]) * np.uint64(1 << r)
        for axis in range(k):
            src = np.moveaxis(good, axis, 0)
            out = np.empty_like(src)
            for x in V:
                out[x] = np.bitwise_or.reduce(src[moves[x]], axis=0)
            good = np.moveaxis(out, 0, axis)
        nxt = immediate | good
        if np.array_equal(nxt, win):
            return None, t
        win = nxt
        t += 1

def indices(z):
    while z:
        b = z & -z
        yield b.bit_length()-1
        z ^= b

def classify(A):
    H = [z | (1 << x) for x,z in enumerate(A)]
    h = np.array(H, dtype=np.uint64)
    moves = [np.fromiter(indices(z), dtype=np.intp) for z in H]
    history = []
    for k in (1,2,3):
        start, depth = game(h, moves, k)
        history.append(depth)
        if start is not None:
            return k, start, tuple(history)
    # Previous enumeration guarantees a four-vertex dominating set here.
    pairs = h[:,None] | h[None,:]
    for a in (0,21):
        for b in V:
            hits = np.argwhere((pairs | h[a] | h[b]) == FULL)
            if hits.size:
                return 4, (a,b,*map(int,hits[0])), (*history,1)
    raise AssertionError("Neither the game searches nor four-domination resolved this mask")

counts = Counter()
by_size = {}
examples = {}
for m in range(1 << 14):
    A = graph(m)
    if has_path(A):
        continue
    c, start, depths = classify(A)
    counts[c] += 1
    by_size.setdefault(m.bit_count(), Counter())[c] += 1
    examples.setdefault(c, (hex(m), start, depths))

assert sum(counts.values()) == 4621
print("Exact cop numbers across ALL P7-free masks:", sorted(counts.items()))
print("Added orbit count -> cop-number histogram:",
      [(w,dict(sorted(z.items()))) for w,z in sorted(by_size.items())])
print("First mask for each exact cop number (mask, winning start, "
      "fixed-point depths for smaller teams followed by winning depth):", examples)
```
