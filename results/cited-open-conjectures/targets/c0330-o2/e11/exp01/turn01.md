```python
from collections import Counter
from itertools import combinations, permutations
from math import comb

k, m, r, D = 5, 15, 10, 11
p = (5*m - 4 + 5)//6
Q = comb(k, 2) - (k-1) + 1
threshold = comb(m, 2) - p + 1
slack = [D*(r-j) + j*j + 2*Q - threshold for j in range(r+1)]
print("p, Q, improvement threshold:", p, Q, threshold)
print("maximum overlap slack for j=0,...,10:", slack)
assert slack[5] == slack[6] == 0

def profiles(j):
    # Counts omitted from I,A,B,C. Allow any |C|, so rejection is uniform in s.
    for u in range(r-j+1):
        for a in range(j+1):
            for b in range(j+1):
                c = r-u-a-b
                if c >= 0:
                    yield u, a, b, c

# j=5: repair an arbitrary edge of F[A union C]. C is independent,
# hence at least one A-vertex (an endpoint of this edge) must survive.
rejected = Counter()
left5 = []
for u,a,b,c in profiles(5):
    x,y,z = 5-u, 5-a, 5-b  # surviving I,A,B
    if y == 0:
        continue
    if z:
        # All x common vertices have degree 11 and are not repair endpoints.
        # All y+z block vertices are active because the cross block is full.
        if x+y+z > 5:
            rejected["more than five mandatory path vertices"] += 1
            continue
        assert x+y+z == 5 and c == 0
        if x:
            # Independence of I leaves only ten possible neighbors in A union B.
            rejected["a retained I forces an additional active C"] += 1
            continue
        # All five path positions are occupied by A or B. Consecutive
        # positions of different colors would require a missing host edge.
        assert not any(all(w[t] == w[t+1] for t in range(4))
                       for w in set(permutations("A"*y + "B"*z)))
        rejected["no spanning path across the full complement cut"] += 1
        continue
    if x:
        # At most 5+x omitted neighbors; at most 5-x retained neighbors
        # since all x retained I are active and I is independent.
        assert a+c == x and 5+x + (5-x) < D
        rejected["retained I cannot have degree eleven"] += 1
        continue
    left5.append((u,a,b,c))
print("j=5 projected repair rejections:", dict(rejected))
print("j=5 remaining omissions (u,a,b,c):", left5)
assert left5 == [(5,0,5,0)]

# Consequently each of the seven core edges must delete to an exact
# complement(P5) plus isolates. Starting with any one such deletion,
# restoring the edge uses at most two new vertices: seven labels suffice.
pairs = list(combinations(range(7), 2))
bit = {e: 1 << i for i,e in enumerate(pairs)}
def path_complement(order):
    return sum(bit[tuple(sorted((order[i],order[j])))]
               for i in range(5) for j in range(i+2,5))
targets = {path_complement(w) for w in permutations(range(7),5)}
base = path_complement(tuple(range(5)))
hist = Counter()
for (v,w), extra in bit.items():
    if base & extra:
        continue
    core = base | extra
    successful = sum((core ^ e) in targets for e in bit.values() if core & e)
    hist[(int(v>=5)+int(w>=5), successful)] += 1
print("j=5 core histogram (new endpoints, successful deletions):", sorted(hist.items()))
assert all(successful < 7 for _,successful in hist)

# j=6: repair a cross edge in the full 6-by-6 block. Its endpoints stay.
# Every surviving I is active. Within the block only a marked endpoint
# can lose its last neighbor, and only if the opposite side is a singleton.
left6 = []
for u,a,b,c in profiles(6):
    x,y = 6-a,6-b
    if not x or not y:
        continue
    active = (4-u) + x+y - int(x==1) - int(y==1)
    if active <= 5:
        distances = (10-u-a, 10-u-b)
        left6.append(((u,a,b,c), distances))
print("j=6 profiles passing the activity bound, with distances:", left6)
assert left6 and all(5 in ds for _,ds in left6)
print("Distance 6 forces distance 5; neither survives.")
```
