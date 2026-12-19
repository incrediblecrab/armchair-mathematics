```python
from itertools import product, permutations
from collections import Counter
from math import comb, prod
import random
import numpy as np

# Site 4*a+b: low three bits of a are the C4 parities,
# low two bits of b are the C2 coordinates.
def coords(s):
    a, b = divmod(s, 4)
    return tuple((a >> i) & 1 for i in range(3)) + (b & 1, b >> 1)

# Induced affine group: (a,b) -> (A*a+c, B*b+C*a+d).
P = np.array([
    [c ^ (u if a & 1 else 0) ^ (v if a & 2 else 0) ^
     (w if a & 4 else 0) for a in range(8)]
    for u, v, w in permutations(range(1, 8), 3) if w != u ^ v
    for c in range(8)
], dtype=np.intp)
assert P.shape == (1344, 8)
Bs = [(0, u, v, u ^ v) for u, v in permutations(range(1, 4), 2)]
aff = list(product(range(4), repeat=4))
trans = []
for a in range(8):
    shifts = [d ^ (u if a & 1 else 0) ^ (v if a & 2 else 0) ^
              (w if a & 4 else 0) for d, u, v, w in aff]
    tab = np.array([[[sum(1 << (B[b] ^ h) for b in range(4) if m >> b & 1)
                      for h in range(4)] for B in Bs] for m in range(16)])
    trans.append(tab[:, :, shifts])

radices = (8, 4, 4, 4, 2, 2)
steps = tuple(prod(radices[:i]) for i in range(6))
dim = prod(radices)
allowed = [sum(1 << j for j in range(dim) if (j // d) % r != r - 1)
           for d, r in zip(steps, radices)]
terms = [[(steps[i], allowed[i]) for i, bit in enumerate((1,) + coords(s)) if bit]
         for s in range(32)]

def mul(p, s, adjoint=False):
    out = 0
    if adjoint:
        for d, ok in terms[s]:
            out ^= (p >> d) & ok
    else:
        for d, ok in terms[s]:
            out ^= (p & ok) << d
    return out

def find_core(S):
    sites = [s for s in range(32) if S >> s & 1]
    assert len(sites) == 23
    rng = random.Random(S)
    for attempt in range(1, 65):
        xs = rng.sample(sites, 18)
        p = 1
        for s in xs:
            p = mul(p, s)
        if p:
            assert p == 1 << (dim - 1)
            return sorted(xs), attempt

    # Exhaustive fallback: split the five omissions between disjoint halves.
    # Applying transposed multiplication to the top coefficient functional
    # makes the parity of the bitset intersection the desired coefficient.
    def halves(xs, adj):
        buckets = [[] for _ in range(6)]
        def rec(i, k, p, mask):
            if not p:
                return
            if i == len(xs):
                buckets[k].append((p, mask))
                return
            s = xs[i]
            rec(i + 1, k, mul(p, s, adj), mask | (1 << s))
            if k < 5:
                rec(i + 1, k + 1, p, mask)
        rec(0, 0, (1 << (dim - 1)) if adj else 1, 0)
        return buckets
    left, right = halves(sites[:11], False), halves(sites[11:], True)
    for k in range(6):
        for p, m in left[k]:
            for q, n in right[5-k]:
                if (p & q).bit_count() & 1:
                    return [s for s in sites if (m | n) >> s & 1], 65
    return None, 0

def tagged_dp(xs):
    dp = np.zeros(radices, dtype=np.int32)
    dp[(0,) * 6] = 1
    for s in xs:
        dp += np.roll(dp, (1,) + coords(s), axis=tuple(range(6)))
    return dp

def exact_layers(xs):
    dp = np.zeros((13,) + radices[1:], dtype=np.int32)
    dp[(0,) * 6] = 1
    for s in xs:
        dp[1:] += np.roll(dp[:-1], coords(s), axis=(1, 2, 3, 4, 5))
    return [int(dp[(k,) + (0,) * 5]) for k in (4, 12)]

# Classify nine-site complements first by their eight fiber sizes.
patterns = {v for v in product(range(5), repeat=8) if sum(v) == 9}
digits = [[m for m in range(16) if m.bit_count() == k] for k in range(5)]
pattern_orbits = reps = weight = good_weight = 0
fail = []
attempts = Counter()
example = None
full = (1 << 32) - 1
while patterns:
    v = min(patterns)
    va = np.array(v)
    images = va[P]
    stab = P[np.all(images == va, axis=1)]
    count_orbit = 1344 // len(stab)
    patterns.difference_update(map(tuple, images.tolist()))
    pattern_orbits += 1

    # Mixed-radix ranks enumerate all complements with this size vector.
    opts = [digits[n] for n in v]
    stride = []
    costs = []
    size = 1
    for i, os in enumerate(opts):
        stride.append(size)
        rk = np.zeros(16, dtype=np.int32)
        rk[os] = np.arange(len(os), dtype=np.int32) * size
        costs.append(rk[trans[i]])
        size *= len(os)
    seen = np.zeros(size, dtype=bool)
    accounted = 0
    for pos in range(size):
        if seen[pos]:
            continue
        masks = np.array([os[(pos // h) % len(os)] for os, h in zip(opts, stride)])
        ids = np.zeros((len(stab), 6, 256), dtype=np.int32)
        for i in range(8):
            ids += costs[i][masks[stab[:, i]]]
        assert not seen[ids].any()
        seen[ids] = True
        assert seen[pos]
        new_total = int(np.count_nonzero(seen))
        orbit_weight = (new_total - accounted) * count_orbit
        accounted = new_total
        S = full ^ sum(int(m) << (4*i) for i, m in enumerate(masks))
        core, attempt = find_core(S)
        reps += 1
        weight += orbit_weight
        attempts[attempt] += 1
        if core is None:
            fail.append((hex(S), orbit_weight))
        else:
            good_weight += orbit_weight
            assert len(core) == len(set(core)) == 18
            dp = tagged_dp(core)
            assert np.all(dp & 1) and int(dp.sum()) == 2**18
            if example is None:
                xs = [s for s in range(32) if S >> s & 1]
                example = dict(sites=xs, core=core, odd_targets=int((dp & 1).sum()),
                               tagged_count_range=(int(dp.min()), int(dp.max())),
                               core_N4_N12=exact_layers(core), full_N4_N12=exact_layers(xs))
    assert accounted == size
assert weight == comb(32, 9)
print("fiber-size orbits:", pattern_orbits, "site-set orbits:", reps)
print("labeled sets:", weight, "with certified core:", good_weight)
print("first-success attempts (0=exhaustively core-free, 65=exhaustive fallback):",
      sorted(attempts.items()))
print("core-free (site mask, orbit size):", fail)
print("canonical-lift example:", example)
```
