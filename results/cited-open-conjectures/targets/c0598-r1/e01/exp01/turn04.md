```python
from collections import Counter
import numpy as np

# Compute the exact cop-number histogram, reducing every game position by
# translating the first cop to index zero before storing its robber bitset.
V = range(42)
U = (1 << 42) - 1
B = np.uint64((1 << 21) - 1)
FULL = np.uint64(U)
power = np.array([1 << x for x in V], dtype=np.uint64)
side = np.arange(42) // 21
rel = np.array([[21*(x//21) + (x-d)%21 for x in V] for d in V])
inner = ((1,4,5,16,17,20), (2,8,10,11,13,19), (3,6,9,12,15,18), (7,14))
cross = ((2,8,11), (3,6,12), (5,17,20), (7,), (9,15,18), (10,13,19))

def diffs(groups, mask, fixed=()):
    return set(fixed).union(*(g for j,g in enumerate(groups) if mask >> j & 1))

def rows(ds, sign, off):
    return [sum(1 << (off+(i+sign*d)%21) for d in ds) for i in range(21)]

inside = [rows(diffs(inner,m),1,0) for m in range(16)]
between = []
for m in range(64):
    ds = diffs(cross,m,(0,1,4,14,16))
    between.append((rows(ds,-1,21),rows(ds,1,0)))

def graph(p,l,b):
    f,g = between[b]
    return [x|y for x,y in zip(inside[p],f)] + [(x<<21)|y for x,y in zip(inside[l],g)]

seconds = sum(1 << x for x in V if x%21 == min(h*x%21 for h in (1,4,16)))

def has_p7(A):
    def dfs(v, free, need):
        nxt = A[v] & free
        if need == 1:
            return bool(nxt)
        later = free & ~A[v]
        if later.bit_count() < need-1:
            return False
        while nxt:
            b = nxt & -nxt
            nxt ^= b
            if dfs(b.bit_length()-1, later, need-1):
                return True
        return False

    for r in (0,21):
        free = U ^ (A[r] | (1 << r))
        nxt = seconds & A[r]
        while nxt:
            b = nxt & -nxt
            nxt ^= b
            if dfs(b.bit_length()-1, free, 5):
                return True
    return False

def classify(A):
    H = [z | (1 << x) for x,z in enumerate(A)]
    h = np.array(H, dtype=np.uint64)
    moves = [[x for x in V if z >> x & 1] for z in H]
    width = max(map(len,moves))
    padded = np.array([xs + [xs[0]]*(width-len(xs)) for xs in moves])

    for k in (1,2,3):
        immediate = h[[0,21]].reshape((2,) + (1,)*(k-1))
        for axis in range(1,k):
            shape = [1]*k
            shape[axis] = 42
            immediate = immediate | h.reshape(shape)
        win = immediate
        shift = np.array([x%21 for x in V], dtype=np.uint64).reshape((42,) + (1,)*(k-1))
        rev = np.uint64(21) - shift
        t = 1
        while True:
            hits = np.argwhere(win == FULL)
            if hits.size:
                a,*rest = map(int,hits[0])
                return k, (21*a,*rest), t

            # Universal robber reply: from r, every vertex in N[r] must win.
            good = np.bitwise_or.reduce(
                np.where((win[...,None] & h) == h, power, np.uint64(0)), axis=-1)
            if k == 1:
                raw = good[side]
            elif k == 2:
                raw = good[side[:,None],rel]
            else:
                raw = good[side[:,None,None],rel[:,:,None],rel[:,None,:]]

            # Restore absolute robber coordinates, rotating the two halves separately.
            lo,hi = raw & B, raw >> np.uint64(21)
            expanded = (((lo << shift) | (lo >> rev)) & B) | (
                (((hi << shift) | (hi >> rev)) & B) << np.uint64(21))

            # Existential cop moves; padding duplicates legal moves only.
            pre = np.stack([np.bitwise_or.reduce(expanded[moves[a]],axis=0) for a in (0,21)])
            for axis in range(1,k):
                pre = np.bitwise_or.reduce(np.take(pre,padded,axis=axis),axis=axis+1)
            nxt = immediate | pre
            if np.array_equal(nxt,win):
                break
            assert np.all((nxt & win) == win)
            win = nxt
            t += 1

    pairs = h[:,None] | h[None,:]
    for a in (0,21):
        for b in V:
            hits = np.argwhere((pairs | h[a] | h[b]) == FULL)
            if hits.size:
                return 4, (a,b,*map(int,hits[0])), 1
    raise AssertionError("Not resolved by games through three cops or four-domination")

assert classify(graph(15,0,0))[0] == 1
assert classify(graph(7,0,8))[0] == 2
assert classify(graph(15,15,63))[0] == 1

hist, times, examples = Counter(), Counter(), {}
for b in range(64):
    for p in range(16):
        for l in range(p,16):
            # P_i <-> L_{-i} exchanges p,l and preserves every cross difference.
            A = graph(p,l,b)
            if has_p7(A):
                continue
            c,start,t = classify(A)
            weight = 1 if p == l else 2
            hist[c] += weight
            times[c,t] += weight
            examples.setdefault(c,(hex(p + 16*l + 256*b),start,t))
    if b%16 == 15:
        print("Cross masks completed:", b+1, "cumulative histogram:", dict(hist), flush=True)

assert sum(hist.values()) == 4621
print("Exact cop numbers on P7-free masks:", sorted(hist.items()))
print("Counts by (cop number, optimal worst-case cop turns):", sorted(times.items()))
print("Examples (mask, optimal start encoded P=0..20 and L=21..41, turns):", examples)
```
