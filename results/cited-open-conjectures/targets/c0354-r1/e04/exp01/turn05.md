```python
from itertools import combinations
from math import comb
from hashlib import sha256
from struct import pack
import numpy as np

# Regenerate the packing, then audit it on individual subsets of [17].
# The audit does not assume profile symmetry, either partner rule, or
# maximality of either closure. It uses only ordinary adjacent left shifts.
n, full = 17, (1 << 17) - 1
masks = np.arange(full+1, dtype=np.int32)
pc = np.fromiter((i.bit_count() for i in range(full+1)), np.int32)
rc = [int(f"{full ^ i:017b}"[::-1], 2) for i in range(full+1)]
def pid(a):
    return 9*((a >> 2) & 8191) + 3*pc[a & 3] + pc[a >> 15]

profile = pid(masks)
ids = np.arange(9*8192, dtype=np.int32)
l, r = ids%9//3, ids%3
rep = ((ids//9)<<2) | ((1<<l)-1) | (((1<<r)-1)<<15)
dual = pid(np.array(rc, np.int32)[rep])
h = pid((full ^ rep) | (rep & -rep))
cuts = (*range(2,16), 17)
pref = np.array([pc[rep & ((1<<k)-1)] for k in cuts], np.int8).T
ok = np.any(pref > pref[h], axis=1)
active = ok & ok[dual]
known = (pc[rep & 255] >= 5) & (pc[rep >> 9] <= 3)
def bits(values):
    return int.from_bytes(np.packbits(values, bitorder="little").tobytes(), "little")

def conflict_oracle(slots):
    allbits = (1 << len(slots))-1
    tab = [[[bits(pref[s,j] <= v) for v in range(k+1)]
            for j,k in enumerate(cuts)] for s in (slots, dual[slots])]
    def cone(i, side):
        acc = allbits
        for t,v in zip(tab[side], pref[i]):
            acc &= t[v]
        return acc
    def conflict(i):
        return cone(h[i],0) | cone(h[dual[i]],1)
    return conflict

live = masks[active[profile]]
p = profile[live]
conflict = conflict_oracle(p)
degree = np.zeros(len(ids), np.int32)
for i in ids[active]:
    degree[i] = conflict(i).bit_count()
order = np.lexsort((live, p, degree[p], ~known[p]))
live, p = live[order], p[order]
conflict = conflict_oracle(p)
free = (1 << len(live))-1
groups = []
while free:
    available = free
    group = []
    while available:
        bit = available & -available
        j = bit.bit_length()-1
        group.append(int(live[j]))
        free ^= bit
        available &= free & conflict(p[j])
    groups.append(group)

flat = np.array([a for g in groups for a in g], np.int32)
sizes = np.array(list(map(len,groups)), dtype="<u4")
profile_digest = sha256(sizes.tobytes() + profile[flat].astype("<u4").tobytes()).hexdigest()
assert profile_digest == "f8a25f2960d53d4d1eb0bbd0d5957c50751f08b85a2e8c85beaaa3937bf7da3f"
print("profile packing reproduced:", profile_digest, flush=True)

# From this point on the proof checker treats the groups as arbitrary
# lists of raw 17-bit masks. Every omitted mask must be impossible, and
# every two masks placed in the same list must be incompatible.
def move_left_avoiding(a,b):
    c = 0
    while b:
        j = b & -b
        allowed = (2*j-1) & ~c
        choices = (allowed & ~a) or allowed
        assert choices
        c |= choices & -choices
        b ^= j
    return c

def check_left_move(b,c):
    # Sorting the occupied positions, c_i <= b_i for all i is equivalent
    # to reachability by successive 01 -> 10 moves.
    assert b.bit_count() == c.bit_count()
    while b:
        x,y = b & -b,c & -c
        assert y <= x
        b ^= x
        c ^= y

trace = sha256()
def verify_conflict(a,b):
    c = move_left_avoiding(a,b)
    if (a & c).bit_count() <= 1:
        kind = 0
    else:
        c = rc[move_left_avoiding(rc[a],rc[b])]
        assert (a | c).bit_count() >= 16, (a,b,c)
        kind = 1
    check_left_move(b,c)
    trace.update(pack("<IIIB",a,b,c,kind))
    return kind

seen = bytearray(full+1)
pair_counts = [0,0]
for g in groups:
    for a in g:
        assert not seen[a]
        seen[a] = 1
    for a,b in combinations(g,2):
        pair_counts[verify_conflict(a,b)] += 1
self_counts = [0,0]
for a,taken in enumerate(seen):
    if not taken:
        self_counts[verify_conflict(a,a)] += 1
assert sum(seen)+sum(self_counts)==1<<17
print("omitted masks certified individually (intersection / union):",self_counts)
print("within-group mask pairs certified (intersection / union):",pair_counts)
print("group size histogram:",dict(zip(*[a.tolist() for a in np.unique(sizes,return_counts=True)])))
print("concrete packing SHA256 (uint32 LE sizes then masks):",
      sha256(sizes.tobytes()+flat.astype("<u4").tobytes()).hexdigest())
print("checked raw witness trace SHA256:",trace.hexdigest())

def K(m):
    r = m - m%2
    return (1 << (m-r))*sum(comb(r,j) for j in range(r//2+1,r+1))
P = max(K(m)*K(17-m) for m in range(2,16))
family = (pc[masks & 255]>=5) & (pc[masks>>9]<=3)
assert all(sum(int(family[a]) for a in g)==1 for g in groups)
def min_intersection(arr):
    d = np.full(full+1,18,np.int16)
    d[arr] = 0
    for j in range(17):
        lo,hi = np.moveaxis(d.reshape(-1,2,1<<j),1,0)
        np.minimum(lo,hi,out=hi)
    for j in range(17):
        lo,hi = np.moveaxis(d.reshape(-1,2,1<<j),1,0)
        np.minimum(lo,hi+1,out=lo)
    return int(d[full^arr].min())
arr = masks[family]
mi,ma = min_intersection(arr),17-min_intersection(full^arr)
assert (len(groups),len(arr),P,mi,ma)==(17298,17298,17298,2,15)
print("unrestricted upper, attained lower, best product, minimum intersection, maximum union:",
      len(groups),len(arr),P,mi,ma,flush=True)
```
