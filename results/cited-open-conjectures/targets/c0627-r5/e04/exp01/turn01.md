```python
from collections import defaultdict
from functools import lru_cache
from itertools import product
from math import comb
import numpy as np

L = 92
CUT = (1 << (L + 1)) - 1
TARGET = 52

# State a+4*b records residues at the next two coordinates.
def transitions(caps):
    out = [defaultdict(int) for _ in range(16)]
    for x in product(*(range(c + 1) for c in caps)):
        n = sum(x)
        a = (-x[1] - x[3]) % 4
        mid = x[2] + x[3]
        weight = 1
        for c, t in zip(caps, x):
            weight *= comb(c, t)
        for b in range(4):
            dst = (b + mid) % 4 + 4 * (n % 4)
            out[a + 4*b][dst, n] += weight
    return out

tr = [transitions([3 * ((p >> j) & 1) for j in range(4)])
      for p in range(16)]

def minimal(reps):
    keep = {}
    for s in sorted(reps, key=int.bit_count):
        if not any((t & s) == t for t in keep):
            keep[s] = reps[s]
    return keep

def local(width, exclude4):
    # Rows enumerate prefix supports in base 16. The last site only
    # needs transitions to state zero. Local lengths fit in uint64.
    dp = np.zeros((1, 16), dtype=np.uint64)
    dp[0, 0] = 1
    for _ in range(width - 1):
        m = len(dp)
        nxt = np.zeros((16*m, 16), dtype=np.uint64)
        for p, trans in enumerate(tr):
            rows = nxt[p*m:(p+1)*m]
            for src, choices in enumerate(trans):
                for dst, n in choices:
                    rows[:, dst] |= dp[:, src] << n
        dp = nxt
    m = len(dp)
    step = 2 if exclude4 else 1
    dp = dp[::step]
    cap = 4*width - int(exclude4)
    reps = [dict() for _ in range(cap + 1)]
    freq = [0] * (cap + 1)
    for p, trans in enumerate(tr):
        bits = np.zeros(len(dp), dtype=np.uint64)
        for src, choices in enumerate(trans):
            for dst, n in choices:
                if dst == 0:
                    bits |= dp[:, src] << n
        for i, s in enumerate(bits.tolist()):
            support = p*m + i*step
            h = support.bit_count()
            assert s & 1 and s.bit_length() <= 3*h + 1
            freq[h] += 1
            reps[h].setdefault(s, support)
    assert freq == [comb(cap, h) for h in range(cap + 1)]
    result = [minimal(row) for row in reps]
    print("local", width, "supports", sum(freq), "minimal spectra by size",
          list(map(len, result)), flush=True)
    return result

@lru_cache(maxsize=131072)
def sumset(a, b):
    if a.bit_count() < b.bit_count():
        a, b = b, a
    z = 0
    while b:
        bit = b & -b
        z |= a << (bit.bit_length() - 1)
        b -= bit
    return z & CUT

left = local(5, True)
right = local(4, False)
for j in range(1, 5):
    rows = [dict() for _ in range(min(TARGET, 19 + 16*j) + 1)]
    offset = 20 + 16*(j-1)
    for h in range(max(0, TARGET - 16*(4-j)), len(rows)):
        reps = {}
        for v in range(max(0, h-len(left)+1), min(h, 16)+1):
            for a, sa in left[h-v].items():
                for b, sb in right[v].items():
                    s = sumset(a, b)
                    if s not in reps:
                        reps[s] = sa | (sb << offset)
        rows[h] = minimal(reps)
    left = rows
    print("blocks", j+1, "retained spectra", sum(map(len, left)),
          "largest antichain", max(map(len, left)), flush=True)

final = left[TARGET]
assert final
common = CUT
for s in final:
    common &= s
miss = [s for s in final if not (s >> L) & 1]
print("supports covered", comb(83, TARGET), "final minimal spectra", len(final),
      "missing 92 among minimal spectra", len(miss))
print("universally attained block-restricted lengths through 92",
      [i for i in range(L+1) if common >> i & 1])

if miss:
    support = final[miss[0]]
    masks = [(4+t) << i for i in range(21) for t in range(4)
             if support >> (4*i+t) & 1]
    assert len(set(masks)) == TARGET and 4 not in masks

    def indexed_count(extra):
        # Extras 0,1,2,3 initialize the boundary; extra 4 is processed at site 0.
        dp = defaultdict(int)
        for take in product(range(1 + int(extra) + 0), repeat=4):
            _, x1, x2, x3 = take
            dp[x1+x3 + 4*(x2+x3), sum(take)] += 1
        for i in range(21):
            caps = [3 * ((support >> (4*i+t)) & 1) for t in range(4)]
            if i == 0 and extra:
                caps[0] = 1
            trans = transitions(caps)
            nxt = defaultdict(int)
            for (src, h), count in dp.items():
                for (dst, n), weight in trans[src].items():
                    if h+n <= L:
                        nxt[dst, h+n] += count * weight
            dp = nxt
        return dp.get((0, L), 0)

    print("block-miss masks", masks)
    print("unrestricted indexed N92, triples only", indexed_count(False))
    print("unrestricted indexed N92, triples plus [0,1,2,3,4]", indexed_count(True))
```
