```python
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import comb, factorial, prod
import base64, hashlib, struct, zlib

# Certify the cut-pair exclusions used in the joint SAT stage directly from
# the definitions, without assuming that arbitrary sole-crossing cuts are
# Mader's chosen fragments. Opposite arcs remain independent throughout.
V = range(12)
F = (1 << 12) - 1
X, S, Y = range(3)
@cache
def bits(m):
    return tuple(i for i in V if m >> i & 1)

def cut(roles, coordinate):
    return tuple(sum(1 << i for i in V if roles[i][coordinate] == a)
                 for a in (X, S, Y))

def external(row, x, live=F):
    dest = 0
    for i in bits(x):
        dest |= row[i]
    return dest & live & ~x

def closure(row, root, live):
    x = root
    while True:
        t = x | external(row, x, live)
        if t == x:
            return x
        x = t

def transpose(row):
    return [sum(1 << u for u in V if row[u] >> v & 1) for v in V]

deletions = [sum(1 << i for i in t) for k in (0,1,2) for t in combinations(V,k)]
assert len(deletions) == 79
def strong_max(row):
    rev = transpose(row)
    for s in deletions:
        live = F ^ s
        start = live & -live
        if closure(row,start,live) != live or closure(rev,start,live) != live:
            return False
    return True

# Fix the common head at 0 and the ordered distinct tails at 1,2.
# The other nine vertices are interchangeable. A type is their sorted
# multiset of pairs of roles in the two ordered cuts.
record = bytearray()
counts = Counter()
labeled = Counter()
examples = {}
for ordinary in combinations_with_replacement(range(9), 9):
    cells = tuple(divmod(i,3) for i in ordinary)
    if (X,X) not in cells:
        continue
    wt = factorial(9) // prod(factorial(n) for n in Counter(cells).values())
    for second_of_1, first_of_2 in product((S,Y), repeat=2):
        roles = ((Y,Y),(X,second_of_1),(first_of_2,X)) + cells
        x1,s1,y1 = cut(roles,0)
        x2,s2,y2 = cut(roles,1)
        if s1.bit_count()!=2 or s2.bit_count()!=2:
            continue
        if min(x1.bit_count(),y1.bit_count(),x2.bit_count(),y2.bit_count())<2:
            continue
        z = x1 & x2
        union = x1 | x2
        assert z and not (z & 7)
        row = [F ^ (1<<u) for u in V]
        for x,y,tail in ((x1,y1,1),(x2,y2,2)):
            for u in bits(x):
                row[u] &= ~(y ^ int(u==tail))
        for x,y,tail in ((x1,y1,1),(x2,y2,2)):
            assert [(u,v) for u in bits(x) for v in bits(row[u]&y)] == [(tail,0)]

        indeg = sum(a&1 for a in row)
        if indeg < 4:
            tag,side,deleted = 0,0,0
        else:
            side = z
            deleted = external(row,z)
            if deleted.bit_count() <= 2:
                tag = 1
            else:
                tag,side = 2,union
                deleted = 1 | external(row,union,F^1)
            other = F ^ (side | deleted)
            assert side and other and not (side & deleted)
            assert deleted.bit_count() <= 2
            assert not any(row[i] & other for i in bits(side))
        # Independent check using all 79 deletions on the maximal joint graph.
        # If even this graph fails, no assignment of its optional arcs repairs it.
        sc = strong_max(row)
        assert not sc or indeg < 4
        key = (tag,sc)
        counts[key] += 1
        labeled[key] += wt
        examples.setdefault(key,(x1,s1,y1,x2,s2,y2,indeg,side,deleted))
        record.extend(struct.pack("<BHH",tag,side,deleted))

# Independent labeled count: choose both X sides, enforcing intersection,
# then choose their two separators independently while retaining head 0.
expected = sum(comb(9,a-1)*comb(11-a,2)
               *(comb(9,b-1)-comb(10-a,b-1))*comb(11-b,2)
               for a in range(2,9) for b in range(2,9))
assert sum(labeled.values()) == expected
print("tag 0: indegree(0)<4; tag 1: intersection is a sink side;"
      " tag 2: union is a sink side after deleting head 0 and at most one more")
for key in sorted(counts):
    print("(tag,max_graph_strong3)",key,"types",counts[key],"labeled",labeled[key],
          "example (X1,S1,Y1,X2,S2,Y2,indegree,sink_side,deletion)",examples[key])
print("total types",sum(counts.values()),"ordered labeled pairs at fixed head/tails",expected)
print("Same-tail certificates are obtained by transposing all arcs and exchanging X,Y.")
compressed = zlib.compress(record,9)
print("certificate SHA256",hashlib.sha256(record).hexdigest(),
      "bytes",len(record),"compressed",len(compressed))
if len(compressed) <= 8000:
    print("certificate zlib/b85",base64.b85encode(compressed).decode())
```
