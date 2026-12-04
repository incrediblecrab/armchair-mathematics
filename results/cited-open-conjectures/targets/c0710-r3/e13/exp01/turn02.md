```python
from tempfile import mkstemp
import os, time, pickle
from itertools import combinations, permutations
from collections import Counter

# Append a zero column. The original condition now says that all FOUR
# bit patterns occur on any two edge vectors. Complementing any row
# permutes these patterns, so it preserves the condition.
# For either extreme anchor, take its five-coordinate side first. Orient
# the endpoints as (0,0),(0,511), then orient each remaining row so its
# first block has weight <=2. The 15 first blocks must be precisely the
# five singletons and ten doubletons: a repeated class would give an
# edge constant on the anchor's five-coordinate side.
lib = r'''
from itertools import combinations
F, H = 31, 511
U = (1 << 512) - 1
def bits(x):
    while x:
        l = x & -x
        yield l.bit_length() - 1
        x ^= l

# EQ[m][v] indexes all 9-bit words that agree with v everywhere on m.
single = [sum(1 << x for x in range(512) if x >> j & 1) for j in range(9)]
EQ = [[U] * 512]
for m in range(1,512):
    l = m & -m
    prev, ones = EQ[m ^ l], single[l.bit_length()-1]
    EQ.append([prev[v] & (ones if v & l else U ^ ones) for v in range(512)])
pc = [i.bit_count() for i in range(512)]
DIST = [[sum(1 << x for x in range(512) if 5 <= d + pc[x ^ a] <= 9)
         for a in range(512)] for d in range(6)]
anchors = (0, H << 5)
doubletons = tuple((1 << i) | (1 << j) for i,j in combinations(range(5),2))

def domain(base, b):
    # Extended distances must be 5..9: on each side of any edge, the
    # quotient by complement needs >=16 classes (only its endpoints collide).
    out = U
    for a in base:
        out &= DIST[pc[(a & F) ^ b]][a >> 5]
    for i, j in combinations(range(len(base)),2):
        e = base[i] ^ base[j]
        for side in (e, 16383 ^ e):
            m, short = side >> 5, side & F
            eq = EQ[m]
            for k, a in enumerate(base):
                if k == i or k == j:
                    continue
                z = (a ^ b) & short
                if z == 0:
                    out &= ~eq[a >> 5]
                if z == short:
                    out &= ~eq[(a >> 5) ^ H]
            if not out:
                return 0
    return out

def valid(base):
    if len(set(base)) < len(base):
        return False
    edges = [x ^ y for x,y in combinations(base,2)]
    return all((x & y) and (x & ~y) and (y & ~x) and ((x | y) != 16383)
               for x,y in combinations(edges,2))

def singleton_base(ws):
    return anchors + tuple((1 << i) | (w << 5) for i,w in enumerate(ws))
'''
fd, helper = mkstemp(prefix="binary13-anchor-", suffix=".py")
with os.fdopen(fd, "w") as f:
    f.write(lib)
exec(lib)
print("helper:", helper, flush=True)

# A singleton row has outside weight 4 or 5 by distances to BOTH anchors.
# Swapping the two anchors and translating toggles all nine outside bits.
# Permute singleton labels so the majority (weight 4) comes first.
W4 = sum(1 << x for x in range(512) if x.bit_count() == 4)
W5 = sum(1 << x for x in range(512) if x.bit_count() == 5)
start = time.monotonic()
levels = [()]
for k in range(1,6):
    seen, nxt, tables = set(), [], {}
    for prev in levels:
        base = singleton_base(prev)
        dom = domain(base, 1 << (k-1))
        dom &= W4 if k <= 3 else W5 if prev[-1].bit_count() == 5 else W4 | W5
        col = [sum(((v >> j) & 1) << i for i,v in enumerate(prev)) for j in range(9)]
        for w in bits(dom):
            ws = prev + (w,)
            key = bytes(sorted(col[j] | (((w >> j) & 1) << (k-1)) for j in range(9)))
            if key in seen:
                continue
            assert valid(singleton_base(ws))
            n4 = sum(t.bit_count() == 4 for t in ws)
            if n4 not in tables:
                tables[n4] = [
                    bytes(sum(((v >> p[i]) & 1) << i for i in range(k))
                          if v < 1 << k else v for v in range(256))
                    for p in permutations(range(k)) if all((i<n4)==(p[i]<n4) for i in range(k))
                ]
            seen.update(bytes(sorted(key.translate(t))) for t in tables[n4])
            nxt.append(ws)
    levels = nxt
    print("singletons", k, "orbits", len(levels), "by #weight4",
          sorted(Counter(sum(v.bit_count()==4 for v in ws) for ws in levels).items()),
          "elapsed", round(time.monotonic()-start,1), flush=True)

fd, cat = mkstemp(prefix="binary13-anchor-orbits-", suffix=".pkl")
with os.fdopen(fd,"wb") as f:
    pickle.dump(levels,f)
print("catalogue:", cat, flush=True)
if levels:
    stride = max(1,len(levels)//250)
    profiles = [sorted(domain(singleton_base(ws),b).bit_count() for b in doubletons)
                for ws in levels[::stride]]
    print("sample n / empty-domain cases:",len(profiles),sum(not p[0] for p in profiles))
    print("sample min/median/max smallest domain:",min(p[0] for p in profiles),
          sorted(p[0] for p in profiles)[len(profiles)//2],max(p[0] for p in profiles))
    print("sample min/max total domain:", min(map(sum,profiles)),max(map(sum,profiles)))
```
