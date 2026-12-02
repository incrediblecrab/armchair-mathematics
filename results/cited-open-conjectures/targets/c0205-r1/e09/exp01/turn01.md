```python
from itertools import combinations, permutations
from collections import Counter
from hashlib import sha256
import numpy as np

# Paths: x0 y0 x1 y1 x2 | x3 y2 x4 y3 | y4 x5 y5 | x6 y6.
# H entries are (y-tail, x-head); matching entries are (x-tail, y-head).
H = ((0,0),(0,1),(1,1),(1,2),(2,3),(2,4),(3,4),(4,5),(5,5),(6,6))
V = range(7)
F = 127
def mask(vertices):
    return sum(1 << v for v in vertices)

triples = [mask(t) for t in combinations(V, 3)]
raw = [tuple(zip(xs, ys)) for xs in combinations(V, 3) for ys in permutations(V, 3)]

def image(m, p5, p3):
    return tuple(sorted((
        2-x if p5 and x in (0,2) else x,
        (1-y if p5 and y in (0,1) else 9-y if p3 and y in (4,5) else y)
    ) for x,y in m))

group = [(0,0),(1,0),(0,1),(1,1)]
weights = Counter()
fixed = [0]*4
for m in raw:
    imgs = [image(m,*g) for g in group]
    for i,img in enumerate(imgs):
        fixed[i] += img == m
    weights[min(imgs)] += 1
reps = sorted(weights)
assert fixed == [7350,650,2100,120] and len(reps) == 2555
print("labelled, fixed, orbit-size histogram:", len(raw), fixed,
      sorted(Counter(weights.values()).items()), flush=True)

all_reps = (1 << len(reps))-1
xgroups = {t:0 for t in triples}
ygroups = {t:0 for t in triples}
cells = [[0]*7 for _ in V]
for i,m in enumerate(reps):
    bit = 1 << i
    xgroups[mask(x for x,y in m)] |= bit
    ygroups[mask(y for x,y in m)] |= bit
    for x,y in m:
        cells[x][y] |= bit

# avoid[A][B] is the bitset of reps having no interface edge A -> B.
bad = [[0]*128 for _ in V]
for x in V:
    for b in range(1,128):
        p = b & -b
        bad[x][b] = bad[x][b^p] | cells[x][p.bit_length()-1]
avoid = [[all_reps]*128]
for a in range(1,128):
    p = a & -a
    avoid.append([avoid[a^p][b] & ~bad[p.bit_length()-1][b] for b in range(128)])

# Exact capacitated Hall test for each internal matrix, transposing the Y
# matrix so in both cases its matched rows have demand 2 and other rows 3.
# For every row subset T, demand(T) must be <= sum over columns j of
# min(colsum[j], number of allowed cells in T at j). These are precisely
# the source/sink min-cut inequalities with unit capacities on cells.
T = np.arange(128, dtype=np.int16)
pc = np.array([i.bit_count() for i in range(128)], dtype=np.int16)
tm = np.array(triples, dtype=np.int16)
demand = 3*pc[:,None] - pc[T[:,None] & tm[None,:]]

def side_table(cols, groups):
    assert sum(cols) == 18
    table = [[],[],[]]
    for a in range(128):
        free = F ^ a
        b = free
        while True:
            s = (free ^ b).bit_count()
            if s <= 2:
                capacity = np.zeros(128, dtype=np.int16)
                for j,c in enumerate(cols):
                    allowed = F ^ (1 << j)
                    if b & (1 << j):
                        allowed &= ~a
                    capacity += np.minimum(c, pc[T & allowed])
                ok = np.all(demand <= capacity[:,None], axis=0)
                bits = 0
                for j in np.flatnonzero(ok):
                    bits |= groups[triples[j]]
                table[s].append((a,b,bits))
            if b == 0:
                break
            b = (b-1) & free
    return table

xt = side_table([4-sum(x==j for y,x in H) for j in V], xgroups)
yt = side_table([4-sum(y==j for y,x in H) for j in V], ygroups)
cross = [[sum(1 << e for e,(y,x) in enumerate(H)
              if ly & (1 << y) and rx & (1 << x))
          for rx in range(128)] for ly in range(128)]

supported = [0]*10
cut_counts = [0]*10
tested = single = 0
for s in range(3):
    for lx,rx,xbits in xt[s]:
        for ry,ly,ybits in yt[2-s]:
            if not (lx or ly) or not (rx or ry):
                continue
            tested += 1
            h = cross[ly][rx]
            if h == 0 or h & (h-1):
                continue
            single += 1
            bits = xbits & ybits & avoid[lx][ry]
            if bits:
                e = h.bit_length()-1
                supported[e] |= bits
                cut_counts[e] += 1
assert tested == 372554

orbit_hist = Counter()
label_hist = Counter()
audit = sha256()
scores = []
for i,m in enumerate(reps):
    h = sum(((b >> i) & 1) << e for e,b in enumerate(supported))
    scores.append(h)
    orbit_hist[h.bit_count()] += 1
    label_hist[h.bit_count()] += weights[m]
    audit.update((",".join(str(7*x+y) for x,y in m) + f":{h:03x}\n").encode())
best = max(orbit_hist)
print("ordered cuts; cuts crossing one heavy arc:", tested, single)
print("cuts feasible for at least one representative, by heavy arc:", cut_counts)
print("independent support histogram (score, orbits, labelled):",
      [(j,orbit_hist[j],label_hist[j]) for j in sorted(orbit_hist)])
print("support audit sha256:", audit.hexdigest())
print("best representatives (first 8), interfaces and missing (y,x) arcs:",
      [(m,[H[e] for e in range(10) if not h & (1 << e)])
       for m,h in zip(reps,scores) if h.bit_count()==best][:8])
print("representatives requiring a joint test:", orbit_hist[10])
```
