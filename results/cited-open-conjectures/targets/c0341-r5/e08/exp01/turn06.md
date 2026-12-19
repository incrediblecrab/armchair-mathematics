```python
from fractions import Fraction
from itertools import combinations
from collections import Counter, deque

# Reduction certificate, independent of edge parity. In a nine-angulation
# with no removable ear, a face of a leafless connected subgraph containing
# r original faces has perimeter >= dmin(r). For r=2 its perimeter cannot
# be 4 or 6: it would enclose a single ear of length 7 or 6 respectively.
# This calculation does NOT require the subgraph to be 2-connected.
def dmin(r):
    return 9 if r % 2 else 8 if r == 2 else 4

def parts(n, lo=1):
    if not n:
        yield ()
    for r in range(lo, n+1):
        for t in parts(n-r, r):
            yield (r,)+t

print("f, partitions with >=2 parts, max leafless density 2m/n,"
      " maximizing partition, Thm 1 upper bound")
for f in range(2, 13, 2):
    vals = []
    for p in parts(f):
        h = len(p)
        if h < 2:
            continue
        perimeter = sum(map(dmin, p))
        assert not perimeter % 2
        m = perimeter//2
        n = m-h+2
        # For h>=2 the ratio 2m/(m-h+2) is nonincreasing in m.
        vals.append((Fraction(2*m,n), p))
    rho, p = max(vals)
    bound = 36/(18-rho)
    assert rho <= Fraction(18,7) and bound < Fraction(7,3)
    print(f, len(vals), rho, p, bound)

# Verify the uncrossing used to fold a non-nine face. A maximal protected
# rim run of t edges is on a nine-cycle; the next consecutive pair is
# protected by another nine-cycle. Off-run path lengths are 9-t and 7.
# Their endpoints alternate. At ANY common vertex split these lengths as
# a+c and b+d. Odd closed walks shorter than nine are impossible.
counts = Counter()
for t in range(2,9):
    for a in range(10-t):
        c = 9-t-a
        for b in range(8):
            d = 7-b
            short_pair = (a+b+t-1, c+d+1)
            long_pair = (a+d+t+1, b+c+1)
            assert sum(short_pair)==16 and sum(long_pair)==18
            if any(w % 2 and w < 9 for w in short_pair+long_pair):
                counts["short odd walk contradiction"] += 1
            else:
                assert long_pair == (9,9)
                counts["nine-cycle extends protected run"] += 1
print("fold split certificates:", dict(counts))

# Exact palette certificates for BOTH removable ear lengths, including
# the extreme endpoint overlaps. For larger palettes partition both
# endpoint sets and their complement into q seven-color blocks; per-block
# intersection sizes in {0,1,2,3} can sum to any intersection <=3q.
T = [sum(1<<j for j in c) for c in combinations(range(7),3)]
for length in (6,7):
    layers = [{7:None}]
    for step in range(length):
        layers.append({y:x for x in layers[-1] for y in T if not x&y})
    assert set(layers[-1]) == set(T)
    for overlap in range(4):
        end = min(y for y in T if (7&y).bit_count()==overlap)
        path=[end]
        for k in range(length,0,-1):
            path.append(layers[k][path[-1]])
        path.reverse()
        assert path[0]==7 and all(x.bit_count()==3 for x in path)
        assert not any(a&b for a,b in zip(path,path[1:]))
        print("ear length, overlap, path of triple masks:",length,overlap,path)
```
