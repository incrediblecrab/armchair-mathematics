```python
from itertools import combinations, permutations
from collections import Counter
import math
import numpy as np

# Split the five-cube into two four-cubes. Normalize the smaller slice under
# four-cube isometries; leave the opposite slice completely unrestricted.
V = range(16)
maps = [tuple(b ^ sum(((v >> i) & 1) << pi[i] for i in range(4)) for v in V)
        for pi in permutations(range(4)) for b in V]
by_size = [np.array([j for j in range(1024) if j.bit_count() == t], dtype=int)
           for t in range(11)]

def q4batch(H):
    m = len(H)
    low = np.zeros((m, 1024), dtype=np.uint8)
    carry = np.zeros_like(low)
    for i in range(10):
        w = 1 << i
        v = H[:, i:i+1]
        low[:, w:2*w] = low[:, :w] ^ v
        carry[:, w:2*w] = carry[:, :w] ^ (low[:, :w] & v)
    total = low[:, -1]
    accept = np.zeros(m, dtype=bool)
    # Counts x_i = 2 + 1_{i in D} - 2*1_{i in F} range from 0 to 3.
    # Length 20 iff |D|=2|F|. Modulo 4 requires XOR(D)=0 and
    # XOR(F) = XOR(H) XOR bit1(sum_{i in D} v_i), coordinatewise.
    for l in range(2, 6):  # l=1 impossible (distinct vertices); l=0 needs total=0
        a = np.flatnonzero(~accept & (total != 0))
        if not len(a):
            break
        f = low[np.ix_(a, by_size[l])]
        masks = np.bitwise_or.reduce(np.left_shift(np.uint32(1), f.astype(np.uint32)), axis=1)
        ix = np.ix_(a, by_size[2*l])
        target = (total[a, None] ^ carry[ix]).astype(np.uint32)
        accept[a] = np.any((low[ix] == 0) & (((masks[:, None] >> target) & 1) != 0), axis=1)
    return total != 0, accept

def brute(H):
    from itertools import product
    for x in product(range(4), repeat=10):
        if sum(x) == 20 and all(sum(k for k,v in zip(x,H) if (v >> j) & 1) % 4 == 0
                                for j in range(5)):
            return True
    return False

total_checked = total_failed = 0
fail_examples = []
for s in range(6):
    As = set(combinations(V, s))
    Bs = np.array(list(combinations(range(16, 32), 10-s)), dtype=np.uint8)
    processed = checked = failed = 0
    while As:
        A = min(As)
        orbit = {tuple(sorted(f[v] for v in A)) for f in maps}
        As.difference_update(orbit)
        weight = len(orbit) * (2 if s < 5 else 1)
        for start in range(0, len(Bs), 256):
            B = Bs[start:start+256]
            H = np.concatenate((np.broadcast_to(np.array(A, dtype=np.uint8), (len(B), s)), B), axis=1)
            eligible, ok = q4batch(H)
            if processed == 0 and start == 0:
                for j in np.flatnonzero(eligible)[:2]:
                    assert bool(ok[j]) == brute(tuple(map(int, H[j])))
            checked += weight * int(eligible.sum())
            bad = np.flatnonzero(eligible & ~ok)
            failed += weight * len(bad)
            for j in bad[:max(0, 10-len(fail_examples))]:
                fail_examples.append(tuple(map(int, H[j])))
        processed += 1
    total_checked += checked
    total_failed += failed
    print("smaller slice, slice orbits, eligible, no heavy q=4 witness:", s, processed, checked, failed, flush=True)
# Character orthogonality for size-10 subsets, as an independent coverage check.
zero = (math.comb(32,10) - 31*math.comb(16,5))//32
assert total_checked == math.comb(32,10) - zero
print("rank 5 eligible, heavy-only failures at q=4:", total_checked, total_failed)
print("failure examples:", fail_examples)
```
