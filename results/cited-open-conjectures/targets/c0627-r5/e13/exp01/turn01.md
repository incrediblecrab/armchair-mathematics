```python
from itertools import combinations, product
from collections import Counter
from functools import lru_cache

# Choose one normalized parity set for each dependency weight multiset.
base = (0, 1, 2, 4, 8)
types = {}
for tail in combinations(sorted(set(range(16)) - set(base)), 3):
    p = base + tail
    weights = []
    for s in range(1, 256):
        if s.bit_count() % 2:
            continue
        v = 0
        for i in range(8):
            if s >> i & 1:
                v ^= p[i]
        if v == 0:
            weights.append(s.bit_count())
    assert len(weights) == 7
    types.setdefault(tuple(sorted(weights)), tail)
assert len(types) == 3

# Packet sums have even fifth coordinate. Encode (a,b,c,d,2h) by
# a+4b+16c+64d+256h. Pack all 25 exact-length layers into one integer.
W = 512
unit = (1 << W) - 1
rep = sum(1 << (W*j) for j in range(25))
rot = {}
for step, order in ((1,4), (4,4), (16,4), (64,4), (256,2)):
    for t in range(1, order):
        lo = sum(1 << i for i in range(W) if (i // step) % order < order-t)
        rot[step, t] = (lo*rep, (unit ^ lo)*rep, step*t, step*(order-t))

ops = []
double = []
for x in range(W):
    acts, xx = [], 0
    for step, order in ((1,4), (4,4), (16,4), (64,4), (256,2)):
        t = x // step % order
        if t:
            acts.append(rot[step,t])
        xx += step * (2*t % order)
    ops.append(acts)
    double.append(xx)

def move(bits, x):
    for lo, hi, l, r in ops[x]:
        bits = ((bits & lo) << l) | ((bits & hi) >> r)
    return bits

def packet(bits, x):
    # (1+X)(1+X^2) on Boolean support makes exactly the choices 0,1,2,3.
    bits |= move(bits, x) << W
    return bits | (move(bits, double[x]) << (2*W))

def lifts(p):
    low = sum(((p >> i) & 1) << (2*i) for i in range(4))
    return [low + sum(((h >> i) & 1) << (2*i+1) for i in range(4))
            + ((h >> 4) << 8) for h in range(32)]

def histograms(n, d):
    if d == 1:
        yield (n,)
    else:
        for i in range(n+1):
            for h in histograms(n-i, d-1):
                yield (i,) + h

# A histogram is screened when an attainable (j,0) meets a full H
# packet layer. No packet layer meets a nonidentity quotient coset.
hist = {}
for d in (2,4):
    hist[d] = []
    for h in histograms(11, d):
        a = [0]*d
        a[0] = 1  # bit j denotes attainable indexed-subset length j
        for v, count in enumerate(h):
            for _ in range(count):
                a = [a[b] | (a[(b-v) % d] << 1) for b in range(d)]
        hist[d].append((h, a[0] & ~1))

@lru_cache(None)
def survivors(d, full):
    return tuple(h for h, possible in hist[d] if not (possible & full))

initial = 1
for x in (0,1,4,16,64):
    initial = packet(initial, x)

for weights, tail in sorted(types.items()):
    counts = {2:Counter(), 4:Counter()}
    examples = []
    masks = Counter()
    for x in lifts(tail[0]):
        px = packet(initial, x)
        for y in lifts(tail[1]):
            py = packet(px, y)
            for z in lifts(tail[2]):
                bits = packet(py, z)
                d = 2 if (x|y|z) & 256 else 4
                c = counts[d]
                c['lifts'] += 1
                if (bits >> (20*W)) & 1:
                    c['packet20'] += 1
                    continue
                if (bits >> (4*W)) & 1:
                    c['packet4'] += 1
                    continue
                H = (1 << (1024//d)) - 1
                full = sum(1 << j for j in range(1,12)
                           if ((bits >> ((20-j)*W)) & H) == H)
                left = survivors(d, full)
                c['histograms_tested'] += len(hist[d])
                c['histograms_rejected'] += len(hist[d]) - len(left)
                if not left:
                    c['lifts_closed_by_histograms'] += 1
                else:
                    c['lifts_left'] += 1
                    c['lift_hist_pairs_left'] += len(left)
                    masks[d, full, len(left)] += 1
                    if len(examples) < 3:
                        examples.append((x,y,z,d,full,left[:3]))
    assert sum(c['lifts'] for c in counts.values()) == 32**3
    print("weights", weights, "last parity masks", tail)
    for d, c in counts.items():
        print(" quotient order", d, dict(c))
    print(" residual (order,full-length-mask,#hist):frequency", masks.most_common(12))
    print(" first residual examples", examples, flush=True)
```
