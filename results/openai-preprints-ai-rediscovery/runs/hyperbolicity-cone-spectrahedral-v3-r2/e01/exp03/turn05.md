```python
from collections import Counter

E = 255
bad = {3|12, 3|48, 3|192, 12|48, 12|192}
bases = [b for b in range(256) if b.bit_count() == 4 and b not in bad]
r = [max((s & b).bit_count() for b in bases) for s in range(256)]
points = [1 << i for i in range(8)]
ts = [s for s in range(1,256) if s.bit_count() <= 2]
inside = [sum(1 << j for j,t in enumerate(ts) if t & ~s == 0) for s in range(256)]

# If rank(W_S) = r_V(S) + rho(S) with a quadratic cone-preserving
# multiplier, rho has loops Z, rank-one parallel classes, and rank-two
# singletons. Every V-basis has rho=2, so Z and Z union each class
# must be nonspanning. Enumerate exactly those configurations.
def configs(z, left, classes):
    if not left:
        yield classes
        return
    a = left & -left
    yield from configs(z, left ^ a, classes)  # a is rank two
    g = left
    while g:
        if g & a and r[z|g] < 4:
            yield from configs(z, left ^ g, classes+(g,))
        g = (g-1) & left

# Vertices: all full-rho witnesses T of size at most two.
# Locally identify W_i intersect W_T along edges using dimension
# in W_i intersect W_(T union T'). Globally identify the resulting
# planes sum_{i in T} U_i using inclusions or transverse disjoint pairs.
local = [[sum(1 << k for k,u in enumerate(ts) if r[t|u|i] > r[t|u])
          for t in ts] for i in points]
glob = [sum(1 << k for k,u in enumerate(ts)
            if t & u in (t,u) or (not t & u and r[t|u] == (t|u).bit_count()))
        for t in ts]

def connected(nodes, adj):
    frontier = nodes & -nodes
    unseen = nodes ^ frontier
    while frontier and unseen:
        a = frontier & -frontier
        new = unseen & adj[a.bit_length()-1]
        unseen ^= new
        frontier = (frontier ^ a) | new
    return bool(nodes) and not unseen

hist = Counter()
fail = []
for z in range(256):
    if r[z] == 4:
        continue
    for classes in configs(z, E^z, ()):
        full = inside[E] & ~inside[z]
        for g in classes:
            full &= ~inside[z|g]
        ok1 = all(connected(full & inside[E^i], adj) for i,adj in zip(points,local))
        ok2 = connected(full, glob)
        hist[ok1,ok2] += 1
        if not (ok1 and ok2) and len(fail) < 4:
            fail.append((z, classes, ok1, ok2))
print("configuration counts (all local graphs connected, global graph connected):", dict(hist))
print("first failures:", fail)
```
