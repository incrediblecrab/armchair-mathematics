```python
from collections import Counter

m = 512
mask = (1 << m) - 1
cuts = (0, 38, 133, 342, 512)
O = sum(1 << j for l, r in zip(cuts, cuts[1:])
        for j in range(l, r) if (j-l) % 3)
assert O.bit_count() == 340

def rot(B, d):
    d %= m
    return ((B << d) & mask) | (B >> (m-d))

def indices(B):
    while B:
        b = B & -B
        yield b.bit_length()-1
        B ^= b

def hbound(caps):
    return max((k for k, u in enumerate(sorted(caps, reverse=True), 1)
                if u >= k), default=0)

# E uses half-residue coordinates: a in E means 2a is selected.
# If a,f,f+a are selected, an odd z completes a cube with 2a,2f
# whenever f is a difference of two members of S = O intersect (O-a).
# Alternatively two odd generators complete a cube with 2a whenever
# f = i+j+1 with i,j in S. Rotation by t shifts these sums by 2t.
missing_diff, pair_sum = [], []
for a in range(m):
    S = O & rot(O, -a)
    D = P = 0
    for i in indices(S):
        D |= rot(S, -i)
        P |= rot(S, i+1)
        if D == P == mask:
            break
    missing_diff.append(mask ^ D)
    pair_sum.append(P)

# If a is selected, all positions in E intersect (E-a) must be
# missing from both witness sets. This intersection has size >= 2|E|-m.
base = [0] + [(m + b.bit_count())//2 for b in missing_diff[1:]]
print("odds, cyclic 111 count:", O.bit_count(), (O & rot(O,-1) & rot(O,-2)).bit_count())
print("difference-only: universal upper bound, anchors permitting 301:",
      hbound(base), sum(u >= 301 for u in base))

stats = []
for t in range(m):
    T = rot(O,t)
    caps = []
    for a in range(m):
        holes = missing_diff[a] & ~rot(pair_sum[a], 2*t)
        caps.append((m + holes.bit_count())//2)
    caps[0] = 0
    # (x,x,x) forbids 2x when the odd residues x and 3x are occupied.
    for i in indices(T):
        if T >> ((3*i+1) % m) & 1:
            caps[(2*i+1) % m] = 0
    stats.append((hbound(caps), sum(u >= 301 for u in caps), t))
print("all-rotation even upper bounds (bound:frequency):", sorted(Counter(v[0] for v in stats).items()))
print("min/max anchors permitting 301:", min(v[1] for v in stats), max(v[1] for v in stats))
print("weakest bounds (even bound, eligible anchors, rotation):", sorted(stats, reverse=True)[:12])
```
