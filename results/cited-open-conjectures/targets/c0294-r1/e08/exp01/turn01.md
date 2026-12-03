```python
from collections import Counter
from itertools import combinations, permutations, product

# Outside vertices are 0..3. Bit i of an anchor mask means anchor -> i.
V = range(4)
edges = list(combinations(V, 2))
hist = Counter()
successful = 0
for orientation in range(64):
    arcs = {(i, j) if orientation >> b & 1 else (j, i)
            for b, (i, j) in enumerate(edges)}
    paths = [p for p in permutations(V)
             if all(e in arcs for e in zip(p, p[1:]))]
    covers = [{m for m in range(16)
               if (m >> p[0]) & 1 and not ((m >> p[-1]) & 1)}
              for p in paths]
    good = set.union(*covers)

    # Independent check: a 5-tournament is strong iff it has no source or sink.
    by_degree = set()
    for m in range(16):
        degrees = [m.bit_count()] + [
            sum((i, j) in arcs for j in V) + 1 - ((m >> i) & 1) for i in V]
        if min(degrees) > 0 and max(degrees) < 4:
            by_degree.add(m)
    assert good == by_degree
    successful += len(good)
    size = next(s for s in range(1, len(paths) + 1)
                if any(set.union(*cs) == good for cs in combinations(covers, s)))
    hist[size] += 1
print("minimum path-cover size : labeled outside tournaments", sorted(hist.items()))
print("successful local masks out of 1024:", successful)
assert max(hist) <= 4

# Offset matching with key a is {(x,x+a1,x+a2,x+a3): x in Z/r}.
# Check disjointness within matchings and exact partition across matchings.
for r in range(1, 10):
    seen = set()
    for a in product(range(r), repeat=3):
        M = [(x,) + tuple((x + t) % r for t in a) for x in range(r)]
        assert all(len(set(col)) == r for col in zip(*M))
        assert not seen.intersection(M)
        seen.update(M)
    assert len(seen) == r**4
print("offset partition checked for r=1..9; inverse key is (y-x,z-x,w-x) mod r")

# Trim to S incidences, so the integer convex minimum uses only q and q+1.
# Return twice the excess over the no-cycle upper bound (strictly positive wins).
def certificate(k, r):
    h = k - 1
    B = 4*r
    S = (3*r*r + 7)//8
    q, t = divmod(S, B)
    excess2 = (B-t)*q*(q-h) + t*(q+1)*(q+1-h) - h*r*(r-1)
    return S, q, t, excess2

print("k cutoff | (S,q,#larger,twice_excess) at cutoff-1 and cutoff")
for k in range(3, 9):
    h = k-1
    # For every r >= 40h the mean is in the increasing range and
    # 9r^2-352hr+256h = r(9r-352h)+256h > 0.
    tail = 40*h
    misses = [r for r in range(k, tail+1) if certificate(k, r)[-1] <= 0]
    cutoff = max(misses) + 1
    assert certificate(k, tail)[-1] > 0
    print(k, cutoff, certificate(k, cutoff-1), certificate(k, cutoff),
          "earlier isolated passes:", [r for r in range(k, cutoff) if r not in misses])
```
