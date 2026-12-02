```python
from array import array
from collections import defaultdict
from functools import cache

def partitions(n, cap):
    if n == 0:
        yield ()
    for x in range(min(n, cap), 0, -1):
        for tail in partitions(n - x, x):
            yield (x,) + tail

def partition_number(n):
    p = [1] + [0] * n
    for x in range(1, n + 1):
        for i in range(x, n + 1):
            p[i] += p[i - x]
    return p[n]

# Number each leg's edges from its tip toward the hub, legs in order A,B,2,1.
def encode(groups, legs):
    mask = offset = 0
    for group, length in zip(groups, legs):
        used = 0
        for size in group:
            used += size
            assert used <= length
            mask |= 1 << (offset + used - 1)
        offset += length
    return mask

def decode(mask, legs):
    detached = []
    for length in legs:
        bits = mask & ((1 << length) - 1)
        prev = 0
        while bits:
            bit = bits & -bits
            end = bit.bit_length()
            detached.append(end - prev)
            prev = end
            bits ^= bit
        mask >>= length
    assert mask == 0
    hub = 1 + sum(legs) - sum(detached)
    return tuple(sorted([hub] + detached, reverse=True))

def witness(p, legs):
    A, B, _, _ = legs
    for i, hub in enumerate(p):
        if i and p[i-1] == hub:
            continue
        nonhub = p[:i] + p[i+1:]
        for short1 in ((1,), ()):
            for short2 in ((2,), (1, 1), (1,), ()):
                small = short1 + short2
                if any(nonhub.count(x) < small.count(x) for x in set(small)):
                    continue
                rest = list(nonhub)
                for x in small:
                    rest.remove(x)
                lo = max(0, sum(rest) - A)
                if lo > B:
                    continue
                reach = [1]
                for x in rest:
                    reach.append(reach[-1] | (reach[-1] << x))
                s = (reach[-1] & ((1 << (B+1)) - 1)).bit_length() - 1
                if s < lo:
                    continue
                a, b = [], []
                for j in range(len(rest)-1, -1, -1):
                    x = rest[j]
                    if (reach[j] >> s) & 1:
                        a.append(x)
                    else:
                        b.append(x)
                        s -= x
                assert s == 0
                return encode((a, b, short2, short1), legs)
    return None

# Independent edge-cut count. State (r,h,f): r is the open root
# component size; h is the unique closed odd size (0 if none); f cuts.
# Closed singleton or multiple closed odd components cannot contribute.
unit = {(1, 0, 0): 1}

def join(left, right):
    out = defaultdict(int)
    for (r, h, f), u in left.items():
        for (q, j, g), v in right.items():
            if h and j:
                continue
            odd, cuts, ways = h or j, f + g, u * v
            out[r + q, odd, cuts] += ways                 # keep joining edge
            if q % 2 == 0:
                out[r, odd, cuts + 1] += ways            # cut: close even q
            elif q >= 3 and not odd:
                out[r, q, cuts + 1] += ways              # cut: close odd q
    return out

@cache
def path(size):
    return unit if size == 1 else join(unit, path(size - 1))

def cut_certificate(legs):
    d = unit
    for size in legs:
        d = join(d, path(size))
    k = (1 + sum(legs) - 3) // 2
    H = [0] * (k + 1)
    for (r, h, f), ways in d.items():
        if r % 2:
            if r == 1 or h:
                continue
            h = r
        if h:
            H[f] += h * ways
    coeff = sum((-1 if (k-f) % 2 else 1) * (1 << f) * h
                for f, h in enumerate(H))
    return H, coeff

first = (15, 12)
cases = [first] + [(B+d, B) for B in range(6, 17, 2) for d in (3, 5, 7)
                   if (B+d, B) != first]
certificates = {}  # One cut mask per type, in partitions(n,n) order.
missing_marker = (1 << 64) - 1
for A, B in cases:
    legs = (A, B, 2, 1)
    n = 1 + sum(legs)
    masks, missing = array("Q"), []
    for p in partitions(n, n):
        mask = witness(p, legs)
        if mask is None:
            missing.append(p)
            masks.append(missing_marker)
        else:
            assert decode(mask, legs) == p
            masks.append(mask)
    certificates[A, B] = masks
    total = partition_number(n)
    assert len(masks) == total
    H, coeff = cut_certificate(legs)
    missing.sort(key=lambda p: (len(p), len(set(p)), p))
    print(f"S{legs}: n={n}, witnessed={total-len(missing)}/{total}, "
          f"missing={len(missing)}, coefficient={coeff:+d}", flush=True)
    if missing:
        print("  missing types (up to 6):", missing[:6])
    if (A, B) == first or not missing:
        print("  H[f] = sum of eligible odd component sizes over all f-cuts:", H)
```
