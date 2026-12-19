```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
import numpy as np

r = 5
V = tuple(range(32))
def cube_maps(d):
    for pi in permutations(range(d)):
        f = [sum(((v >> i) & 1) << pi[i] for i in range(d)) for v in range(1 << d)]
        for b in range(1 << d):
            yield tuple(x ^ b for x in f)

maps4 = list(cube_maps(4))
maps5 = list(cube_maps(5))
sizes = [np.array([j for j in range(1024) if j.bit_count() == t]) for t in range(11)]

def hard_rows(H):
    low = np.zeros((len(H), 1024), dtype=np.uint8)
    carry = np.zeros_like(low)
    for i in range(10):
        w = 1 << i
        v = H[:, i:i+1]
        low[:, w:2*w] = low[:, :w] ^ v
        carry[:, w:2*w] = carry[:, :w] ^ (low[:, :w] & v)
    total = low[:, -1]
    a = np.flatnonzero(total != 0)
    for l in range(2, 6):
        if not len(a):
            break
        f = low[np.ix_(a, sizes[l])].astype(np.uint32)
        masks = np.bitwise_or.reduce(np.uint32(1) << f, axis=1)
        ix = np.ix_(a, sizes[2*l])
        target = (total[a, None] ^ carry[ix]).astype(np.uint32)
        ok = np.any((low[ix] == 0) & (((masks[:, None] >> target) & 1) != 0), axis=1)
        a = a[~ok]
    return a

known = set()
reps = []
for s in range(6):
    As = set(combinations(range(16), s))
    Bs = np.array(list(combinations(range(16, 32), 10-s)), dtype=np.uint8)
    while As and len(known) < 52608:
        A = min(As)
        As.difference_update(tuple(sorted(f[v] for v in A)) for f in maps4)
        for start in range(0, len(Bs), 256):
            B = Bs[start:start+256]
            H = np.concatenate((np.broadcast_to(np.array(A, dtype=np.uint8), (len(B), s)), B), axis=1)
            for j in hard_rows(H):
                h = tuple(map(int, H[j]))
                if h not in known:
                    orb = {tuple(sorted(f[v] for v in h)) for f in maps5}
                    assert not (known & orb)
                    known.update(orb)
                    reps.append((h, len(orb)))
            if len(known) == 52608:
                break
assert len(known) == 52608
print("rank-5 q=4 heavy failures: labeled supports, full cube orbits:", len(known), len(reps), flush=True)

# Packed integer coordinates in base 32; a carry plus a digit sum never exceeds 20.
places = [32**i for i in range(6)]
av = [1 + sum(places[i+1] for i in range(5) if (v >> i) & 1) for v in V]
parity = sum(places)
heavy_first = Counter({2: 62500464-52608})
orbit_first = Counter()
light_checked = Counter()
light_failed = Counter()
cycles = Counter()
examples = {}
for h, w in reps:
    sub = [0]
    for v in h:
        sub += [s + av[v] for s in sub]
    digit = {s: m for m, s in enumerate(sub)}
    bucket = defaultdict(list)
    for s in digit:
        bucket[s & parity].append(s)
    cache = {}
    def step(R):
        out = set()
        for c in R:
            if c not in cache:
                cache[c] = tuple((c+s)//2 for s in bucket[c & parity])
            out.update(cache[c])
        return frozenset(out)
    def accept(R):
        return next((c for c in R if c % 32 == r), None)
    layers = [frozenset({0})]
    while True:
        T = step(layers[-1])
        assert T >= layers[-1]
        z = accept(T)
        if z is not None:
            first = len(layers)
            break
        if T == layers[-1]:
            first = None
            break
        layers.append(T)
    assert first is None or first >= 3
    heavy_first[first] += w
    orbit_first[first] += 1
    if first not in examples:
        x = None
        if first is not None:
            x = [0]*10
            for i in reversed(range(first)):
                c = next(c for c in layers[i] if 2*z-c in digit)
                mask = digit[2*z-c]
                for j in range(10):
                    x[j] += ((mask >> j) & 1) << i
                z = c
            q = 2**first
            assert sum(x) == 5*q and max(x) < q
            assert all(sum(a for a,v in zip(x,h) if v >> j & 1) % q == 0 for j in range(5))
        examples[first] = (h, first, x)
    if first is not None and first <= 4:
        continue
    for v in set(V)-set(h):
        R = frozenset(j*av[v] for j in range(6))
        seen = {}
        n = 0
        while first is None or n+1 < first:
            R = step(R)
            n += 1
            if n < 4:
                continue
            if R in seen:
                cycles[(seen[R], n-seen[R])] += w
                break
            seen[R] = n
            light_checked[n] += w
            if accept(R) is None:
                light_failed[n] += w
                if light_failed[n] == w:
                    print("FULL FAILURE h,v,q,terminal length-carry histogram:",
                          h,v,2**n,sorted(Counter(c % 32 for c in R).items()), flush=True)
print("heavy first exponent n, all labeled eligible supports:", dict(heavy_first))
print("first n on hard orbits:", dict(orbit_first))
print("example per hard outcome (h, n, heavy multiplicities):", examples)
print("full light tests, failures, cycles:", dict(light_checked), dict(light_failed), dict(cycles))
```
