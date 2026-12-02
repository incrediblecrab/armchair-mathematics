```python
import numpy as np
from itertools import product

# These are all P7-free masks not already excluded by a dominating set of size <= 4.
masks = (0xf, 0x8f, 0xf0, 0xf8, 0x807, 0x80f, 0x870, 0x88f, 0x8f0, 0x8f8)
inner = ((1,4,5,16,17,20), (2,8,10,11,13,19), (3,6,9,12,15,18), (7,14))
cross = ((2,8,11), (3,6,12), (5,17,20), (7,), (9,15,18), (10,13,19))
V = range(42)
ALL = np.uint64((1 << 42) - 1)

def graph(mask):
    pp, ll, pl = set(), set(), {0,1,4,14,16}
    for off, group, dest in ((0,inner,pp), (4,inner,ll), (8,cross,pl)):
        for j, diffs in enumerate(group):
            if mask & (1 << (off+j)):
                dest.update(diffs)
    def adjacent(u, v):
        if u == v:
            return False
        if u//21 == v//21:
            return (u-v) % 21 in (pp if u < 21 else ll)
        p, line = sorted((u,v))
        return (p-line) % 21 in pl
    return [[v for v in V if u == v or adjacent(u,v)] for u in V]

def solve(H, k):
    bits = np.array([sum(1 << v for v in h) for h in H], dtype=np.uint64)
    immediate = np.zeros((42,)*k, dtype=np.uint64)
    for i in range(k):
        dims = [1]*k
        dims[i] = 42
        immediate |= bits.reshape(dims)

    # win[C] contains robber positions captured within t cop turns from C.
    win = immediate.copy()
    t = 1
    while True:
        starts = np.argwhere(win == ALL)
        if len(starts):
            return True, t, tuple(map(int, starts[0]))
        # After cops move to D, a robber at r cannot escape the preceding
        # winning region iff every legal reply from r, including pass, is in it.
        good = np.zeros_like(win)
        for r in V:
            good |= ((win & bits[r]) == bits[r]).astype(np.uint64) << np.uint64(r)

        # Existentially choose one legal move for each cop independently.
        for axis in range(k):
            src = np.moveaxis(good, axis, 0)
            out = np.empty_like(src)
            for x in V:
                out[x] = np.bitwise_or.reduce(src[H[x]], axis=0)
            good = np.moveaxis(out, 0, axis)
        nxt = immediate | good
        assert np.all((win & nxt) == win)
        if np.array_equal(nxt, win):
            return False, t, None
        win = nxt
        t += 1

def name(x):
    return ("P" if x < 21 else "L") + str(x % 21)

# Game controls: a 4-cycle requires two cops; a 42-vertex path requires one.
cycle = [[v,(v-1)%42,(v+1)%42] for v in V]
path = [[w for w in (v-1,v,v+1) if w in V] for v in V]
assert not solve(cycle, 1)[0] and solve(cycle, 2)[0]  # 42-cycle
assert solve(path, 1)[:2] == (True,21)

counts = {}
for m in masks:
    H = graph(m)
    outcomes = []
    for k in (1,2,3):
        won, t, start = solve(H,k)
        outcomes.append(("win" if won else "fixed point", t))
        if won:
            counts[k] = counts.get(k,0)+1
            print(hex(m), "exact cop number", k, "optimal start", tuple(map(name,start)),
                  "outcomes by k (cop turns):", outcomes, flush=True)
            break
    else:
        print(hex(m), "unresolved at four cops:", outcomes, flush=True)
print("Exact cop-number histogram for the ten exceptions:", counts)
```
