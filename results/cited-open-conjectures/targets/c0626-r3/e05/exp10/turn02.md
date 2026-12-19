```python
from itertools import combinations, combinations_with_replacement
from collections import Counter, defaultdict
from functools import reduce
from operator import xor
from random import Random
import numpy as np

def insert(basis, mask):
    rhs = 1
    while mask:
        p = mask.bit_length() - 1
        if p not in basis:
            basis[p] = (mask, rhs)
            return True
        row, b = basis[p]
        mask ^= row
        rhs ^= b
    return rhs == 0

def solution(basis):
    z = 0
    for p, (row, rhs) in sorted(basis.items()):
        if ((row & z).bit_count() & 1) != rhs:
            z |= 1 << p
    return z

sizes = (11, 8, 8, 7)
fibres = [t for t, m in zip((0, 1, 3, 4), sizes) for _ in range(m)]
def subtract(h, t, v):
    a, b = divmod(h // 16, 3)
    c, d = divmod(t, 3)
    return 16 * (3*((a-c) % 3) + (b-d) % 3) + ((h % 16) ^ v)

perm = {(t, v): np.array([subtract(h, t, v) for h in range(144)])
        for t in set(fibres) for v in range(16)}

def indexed_dp(labels, count=False):
    f = np.zeros((19, 144), dtype=np.int64 if count else np.bool_)
    f[0, 0] = 1
    history = [f]
    for i, (t, v) in enumerate(zip(fibres, labels, strict=True)):
        p = perm[t, v]
        g = f.copy()
        if count:
            g[1:] += f[:-1][:, p]
        else:
            g[1:] |= f[:-1][:, p]
            if g[18, 0]:
                l, h, mask = 18, 0, 0
                for j in range(i, -1, -1):
                    if not history[j][l, h]:
                        mask |= 1 << j
                        h = int(perm[fibres[j], labels[j]][h])
                        l -= 1
                assert (l, h, mask.bit_count()) == (0, 0, 18)
                assert reduce(xor, (v for j,v in enumerate(labels) if mask >> j & 1)) == 0
                assert all(sum(fibres[j] // d % 3 for j in range(34) if mask >> j & 1) % 3 == 0
                           for d in (1, 3))
                return mask
            history.append(g)
        f = g
    return int(f[18, 0]) if count else None

def decide(x):
    basis = {}
    for call in range(1, 36):
        z = solution(basis)
        labels = [v + 8*((z >> i) & 1) for i, v in enumerate(x)]
        w = indexed_dp(labels)
        if w is None:
            assert indexed_dp(labels, True) == 0
            return labels, call
        assert (w & z).bit_count() % 2 == 0
        old = len(basis)
        if not insert(basis, w):
            return None, call
        assert len(basis) == old + 1
    raise AssertionError("rank bound")

rng = Random(260604)
seen = set()
for mode in ("constant per fibre", "one outlier", "two labels",
             "three labels", "balanced", "unrestricted"):
    hist = Counter()
    for _ in range(32):
        x = []
        for m in sizes:
            if mode == "constant per fibre":
                a = [rng.randrange(8)] * m
            elif mode == "one outlier":
                u, v = rng.sample(range(8), 2)
                a = [u]*(m-1) + [v]
            elif mode in ("two labels", "three labels"):
                alphabet = rng.sample(range(8), 2 if mode == "two labels" else 3)
                a = rng.choices(alphabet, k=m)
            elif mode == "balanced":
                a = (rng.sample(range(8), 8) * 2)[:m]
            else:
                a = [rng.randrange(8) for _ in range(m)]
            rng.shuffle(a)
            x.extend(a)
        key = tuple(x)
        if key in seen:
            continue
        seen.add(key)
        labels, calls = decide(x)
        hist[calls] += 1
        if labels is not None:
            print("COUNTEREXAMPLE:", list(zip(fibres, labels)), "N18 =", indexed_dp(labels, True))
            raise SystemExit
    print(mode, "inconsistent projections by DP calls", sorted(hist.items()), flush=True)

six = [(s, sum(1 << i for i in s)) for s in combinations(range(9), 6)]
bad = []
tested = 0
for a in combinations_with_replacement(range(8), 9):
    tested += 1
    basis = {}
    for s, w in six:
        if reduce(xor, (a[i] for i in s)) == 0 and not insert(basis, w):
            break
    else:
        z = solution(basis)
        assert all(reduce(xor, (a[i] + 8*((z >> i) & 1) for i in s)) != 0
                   for s, _ in six)
        bad.append(a)

extensions = defaultdict(set)
for a in bad:
    for v in set(a):
        b = list(a)
        b.remove(v)
        extensions[tuple(b)].add(v)
partitions = Counter(tuple(sorted(Counter(a).values(), reverse=True)) for a in bad)
extension_hist = Counter(len(extensions.get(a, ()))
                         for a in combinations_with_replacement(range(8), 8))
print("nine-triple profiles:", tested, "admit a six-avoiding bit lift:", len(bad))
print("liftable by multiplicity partition:", sorted(partitions.items()))
print("eight fixed triples: number of possible bad ninth XORs -> profiles:", sorted(extension_hist.items()))
```
