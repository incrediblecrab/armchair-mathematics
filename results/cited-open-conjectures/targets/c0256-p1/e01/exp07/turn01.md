```python
from itertools import combinations_with_replacement
from math import gcd, prod
import numpy as np

N, odd_target, even_target = 256, 84, 77

# If there is no even x with x,2x in A, adjacent even layers have
# a_k + 2*a_{k+1} <= |L_k|. The cubes (o,o,o) also give
# 2*odd_target + 2*a_1 <= 2*|L_0|.
layers = [N >> (k + 1) for k in range(1, 8)]
dp = {a: a for a in range(min(layers[0], N//2 - odd_target) + 1)}
for p, q in zip(layers, layers[1:]):
    dp = {b: max(score + b for a, score in dp.items() if a + 2*b <= p)
          for b in range(q + 1)}
print("without an even doubling pair: even size at most", max(dp.values()), flush=True)
assert max(dp.values()) < even_target

# An even doubling pair with step d forbids 111 along +d on the odd
# residues. For the target 84, each orbit of a given d has the same
# required size: there is one orbit, or every orbit is at capacity.
def orbit_table(L, holes):
    # Index every possible orbit pattern by its first hole and the cyclic
    # gaps between holes. Each gap is 1, 2, or 3; their sum is L.
    deficit = 3*holes - L
    defects = list(combinations_with_replacement(range(holes), deficit))
    gaps = np.full((len(defects), holes), 3, dtype=np.int8)
    jj = np.arange(len(defects))
    if deficit:
        for col in np.array(defects, dtype=np.int16).T:
            gaps[jj, col] -= 1
    gaps = gaps[gaps.min(axis=1) >= 1]
    bitsets, total = [0]*L, 0
    for first in range(3):
        g = gaps[gaps[:, -1] > first]
        m = len(g)
        if not m:
            continue
        pos = np.full((m, holes), first, dtype=np.int16)
        pos[:, 1:] += np.cumsum(g[:, :-1], axis=1, dtype=np.int16)
        rows = np.ones((m, L), dtype=np.uint8)
        rows[np.arange(m)[:, None], pos] = 0
        packed = np.packbits(rows, axis=0, bitorder="little").T.copy()
        for t in range(L):
            bitsets[t] |= int.from_bytes(packed[t].tobytes(), "little") << total
        total += m
    return total, bitsets

tables = {}
for g in (2, 4, 8, 16, 32, 64, 128):
    L, cycles = N//g, g//2
    if cycles*(2*L//3) < odd_target:
        continue
    assert cycles == 1 or cycles*(2*L//3) == odd_target
    tables[g] = orbit_table(L, L - odd_target//cycles)
    print("gcd(step,N), orbit length, admissible orbit patterns:",
          g, L, tables[g][0], flush=True)

def unsheared_filter(d, base, B, H):
    g = gcd(d, N)
    L = N//g
    m, bits = tables[g]
    inv = pow(d//g, -1, L)
    valid = (1 << m) - 1
    for r in range(base, 8, g):
        for j in range(3):
            seen = ended = prev_used = 0
            prev = None
            for u in range(j, B, 3):
                h = [bits[(((r + 8*(u + 3*B*v) - base)//g)*inv) % L]
                     for v in range(H)]
                used = starts = 0
                for v in range(H):
                    start = h[v] & ~h[v-1]
                    valid &= ~(starts & start)
                    starts |= start
                    used |= h[v]
                # Nonempty low rows must be consecutive and have the
                # same cyclic high interval, including its start.
                valid &= ~(ended & used)
                if prev is not None:
                    diff = 0
                    for a, b in zip(prev, h):
                        diff |= a ^ b
                    valid &= ~(prev_used & used & diff)
                if not valid:
                    return 0
                ended |= seen & ~used
                seen |= used
                prev_used, prev = used, h
    return valid

for B, H in ((4, 8), (8, 4), (16, 2)):
    totals = {g: 0 for g in tables}
    feasible_steps = []
    example = None
    for d in range(2, N//2, 2):  # AP avoidance is identical for +d and -d
        g = gcd(d, N)
        if g not in tables:
            continue
        masks = []
        for base in range(1, g, 2):
            masks.append(unsheared_filter(d, base, B, H))
            if not masks[-1]:
                break
        count = prod(t.bit_count() for t in masks)
        totals[g] += count
        if not count:
            continue
        feasible_steps.append((d, count))
        if example is None:
            O = []
            for base, mask in zip(range(1, g, 2), masks):
                rowbit = mask & -mask
                O.extend((base+t*d) % N for t, bits in enumerate(tables[g][1])
                         if bits & rowbit)
            O = set(O)
            assert len(O) == odd_target
            assert not any((o+d) % N in O and (o+2*d) % N in O for o in O)
            example = (d, hex(sum(1 << (o//2) for o in O)))
    print("B,H =", (B,H), "exact (step up to sign, odd projection) counts by gcd:",
          totals, "feasible steps:", feasible_steps,
          "sample (step, odd mask):", example, flush=True)
```
