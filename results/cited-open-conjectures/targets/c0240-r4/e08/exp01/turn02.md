```python
from collections import Counter
from itertools import combinations
from math import comb, gcd
import numpy as np

def rot(x, t, n):
    t %= n
    return ((x << t) | (x >> (n-t))) & ((1 << n)-1)

def orbit(b):
    pos = [p for p in range(21) if (b >> p) & 1]
    return {rot(sum(1 << (a*p % 21) for p in pos), t, 21)
            for a in range(1,21) if gcd(a,21) == 1 for t in range(21)}

# Test for an obstruction to *arbitrary*, not just cyclic-invariant, W:
# a (15-k)-space H inside the forbidden union intersects every k-space.
# Exhaust all such H containing one L_t. By translation we can take t=0.
V = np.arange(1 << 14, dtype=np.uint16)
lo, hi = V & 127, V >> 7
def translation(t):
    x, y = lo, hi
    for _ in range(t % 3):
        x, y = y, x ^ y
    j = t % 7
    return (((x << j) | (x >> (7-j))) & 127) | (
            (((y << j) | (y >> (7-j))) & 127) << 7)
shift = np.stack([translation(t) for t in range(21)])
pi_e = [(1 << (p % 7)) * (1,128,129)[p % 3] for p in range(21)]
assert all(int(shift[t,pi_e[p]]) == pi_e[(p+t)%21]
           for p in range(21) for t in range(21))
parity = np.array([x.bit_count() & 1 for x in range(1 << 14)], dtype=np.uint16)
dot = {r: parity[V & r] for i in range(7) for r in (1<<i,128<<i,129<<i)}
pos = [[next(p for p in range(21) if p%7 == i and p%3 == j)
        for j in range(3)] for i in range(7)]

def obstruction(b):
    rows = []
    sizes = []
    for i, ps in enumerate(pos):
        m = sum(((b >> p) & 1) << j for j,p in enumerate(ps))
        sizes.append(m.bit_count())
        if m == 7:
            rows.extend([1 << i,128 << i])
        elif m in (3,5,6):
            rows.append({3:129,5:1,6:128}[m] << i)
    k = len(rows)
    synd = np.zeros(len(V),dtype=np.uint16)
    for j,r in enumerate(rows):
        synd |= dot[r] << j
    L = V[synd == 0]
    direct = {0}
    for p in range(21):
        if not (b >> p & 1):
            direct |= {x ^ pi_e[p] for x in direct}
    assert set(map(int,L)) == direct and len(L) == 1 << (14-k)
    forbidden = np.zeros(len(V),dtype=bool)
    forbidden[shift[:,L]] = True
    counts = np.bincount(synd[forbidden], minlength=1<<k)
    full = np.flatnonzero(counts[1:] == len(L)) + 1
    v = None
    if len(full):
        v = int(V[synd == full[0]][0])
        H = np.concatenate((L, L ^ v))
        assert len(np.unique(H)) == 1 << (15-k) and forbidden[H].all()
    return (7-sizes.count(0), sizes.count(2)), len(full), v, len(L)

seen = set()
tab, labelled, blocked, blocked_lab = (Counter() for _ in range(4))
examples = {}
for b in range(1 << 21):
    if b.bit_count() != 12 or b in seen:
        continue
    orb = orbit(b)
    seen.update(orb)
    pattern, h, v, size = obstruction(b)
    tab[pattern] += 1
    labelled[pattern] += len(orb)
    if h:
        blocked[pattern] += 1
        blocked_lab[pattern] += len(orb)
        examples.setdefault(pattern, (b,h,v,size))
    if pattern[1] == 1:
        assert h
assert len(seen) == comb(21,12) and sum(tab.values()) == 1228
print("(|U|, number of double triples): classes, labelled, rigorously no W classes, labelled")
for p in sorted(tab):
    print(p, tab[p], labelled[p], blocked[p], blocked_lab[p])
print("no-W totals", sum(blocked.values()), sum(blocked_lab.values()))
print("sample per blocked pattern (B, #blocking extensions, extension vector, |L0|)",
      sorted(examples.items()))

# Rebuild a no-W example from the original definition and audit its anchor bound.
b = sum(1 << p for p in (*range(10),14,15))
pattern,h,v,size = obstruction(b)
three_spaces = []
for t in (0,7,14):
    bt = rot(b,t,21)
    space = {0}
    for p in range(21):
        if not (bt >> p & 1):
            space |= {x ^ pi_e[p] for x in space}
    three_spaces.append(space)
union = set.union(*three_spaces)
assert union == {x for x in range(1<<14) if not (x & (3 | (3<<7)))}
d = ((1<<21)-1) ^ b
blocks = sorted({rot(d,t,21) for t in range(21)})
wit = Counter()
for j,block in enumerate(blocks):
    x = block
    while True:
        wit[x] |= 1 << j
        if not x:
            break
        x = (x-1) & block
weight = Counter(wit.values())
caps = {}
for a in weight:
    m = a.bit_count()
    if m >= 3:
        cap = sum(n for q,n in weight.items() if q.bit_count() >= m and q & a)
        caps[m] = max(caps.get(m,0),cap)
print("B",b,"pattern",pattern,"three |L_t|",[len(s) for s in three_spaces],
      "union size",len(union),"three-way intersection",len(set.intersection(*three_spaces)),
      "max eligible pool by minimum multiplicity",sorted(caps.items()))
```
