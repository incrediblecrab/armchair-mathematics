```python
from itertools import product
from collections import Counter
import numpy as np

# L=(0,1,2), R=(3,4,5) in inner,middle,outer order.
# 6,7 are the odd inner and outer vertices; 8 is the common hub.
# Bit 0 contracts the odd middle vertex left, bit 1 right.
# Test both a triangulated tile and its spanning subgraph with no diagonals.
colors = np.indices((4,) * 8, dtype=np.uint8).reshape(8, -1).T
colors = np.column_stack((colors, np.zeros(len(colors), dtype=np.uint8)))
bits = np.left_shift(np.uint8(1), colors)
pop = np.array([x.bit_count() for x in range(16)])
palette = (1, 2, 3)
p = lambda a: a % 3 + 1

def tile(bit, triangulated):
    m = (1, 4)[bit]
    edges = [(0,6),(6,3),(1,m),(m,4),(2,7),(7,5),  # rings
             (0,1),(1,2),(3,4),(4,5),(6,m),(m,7),  # spokes
             (8,0),(8,3)]
    if triangulated:
        edges += [(0,3),(0,m),(3,m),(2,m),(5,m)]
    adj = [set() for _ in range(9)]
    for u,v in edges:
        if u != v:
            adj[u].add(v)
            adj[v].add(u)
    masks = np.column_stack([
        np.bitwise_or.reduce(bits[:,sorted(n)], axis=1) for n in adj
    ])
    valid = np.ones(len(colors), dtype=bool)
    for v in (6,7):
        valid &= pop[masks[:,v]] >= min(3,len(adj[v]))
    return masks, valid

def assignment(a,b):
    # A candidate subrelation common to both bits. Retain actual masks,
    # not just seam colors: the preceding and following tiles must agree.
    digits = (a,0,p(a), b,0,p(b), a,p(a))
    return sum(x * 4**(7-i) for i,x in enumerate(digits))

for triangulated in (False,True):
    records = {}
    print("triangulated:", triangulated)
    for bit in (0,1):
        masks, valid = tile(bit,triangulated)
        for a,b in product(palette,repeat=2):
            if a == b:
                continue
            j = assignment(a,b)
            if valid[j]:
                records[bit,a,b] = (masks[j,:3],masks[j,3:6],int(masks[j,8]))
        print("bit",bit,"private-valid / enumerated:",int(valid.sum()),len(valid),
              "retained template transitions:",sum(k[0]==bit for k in records))
    for prev,cur in product(range(2),repeat=2):
        passed = 0
        counts = Counter()
        for a,b,c in product(palette,repeat=3):
            if a == b or b == c:
                continue
            x = records.get((prev,a,b))
            y = records.get((cur,b,c))
            if x is None or y is None:
                continue
            seen = tuple(map(int,pop[x[1] | y[0]]))
            counts[seen] += 1
            passed += min(seen) >= 3
        print("join",str(prev)+str(cur),"passed",passed,"/ 12; seam count triples:",dict(counts))
    # Exact cyclic closure in the retained subrelation. Carry the hub mask.
    # Since each transition exists for both bits, intersect over bits to
    # search for witnesses that do not depend on the contraction word.
    if len(records) == 12 and passed == 12:
        for n in (3,4,5,6,7,8,15,32,63):
            states = {(1,0): 1}
            for _ in range(n):
                nxt = Counter()
                for (a,h),count in states.items():
                    for b in palette:
                        if (0,a,b) in records and (1,a,b) in records:
                            h0,h1 = (records[d,a,b][2] for d in (0,1))
                            assert h0 == h1
                            nxt[b,h | h0] += count
                states = nxt
            print("tiles",n,"closed witnesses with initial inner color 1:",
                  sum(count for (a,h),count in states.items() if a==1 and h.bit_count()>=3))
```
