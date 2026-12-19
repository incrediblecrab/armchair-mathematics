```python
from itertools import combinations, permutations
from collections import Counter
import base64, struct, zlib
import numpy as np

D = {0, 1, 3, 9}
U = (1 << 26) - 1
def mask(xs):
    return sum(1 << x for x in xs)
def bits(m):
    while m:
        t = m & -m
        yield t.bit_length() - 1
        m ^= t

lp = [[i for i in range(13) if (i-j) % 13 in D] for j in range(13)]
pl = [[j for j in range(13) if (i-j) % 13 in D] for i in range(13)]
T = np.full((26, 26), -1, dtype=np.int16)
for j, pts in enumerate(lp):
    for x, y in combinations(pts, 2):
        T[x,y] = T[y,x] = 13+j
for i, lines in enumerate(pl):
    for x, y in combinations(lines, 2):
        T[13+x,13+y] = T[13+y,13+x] = i

# An ordered projective frame determines a unique collineation.
frames = [q for q in permutations(range(13), 4)
          if len({int(T[x,y]) for x,y in combinations(q, 2)}) == 6]
assert len(frames) == 5616
frame = frames[0]
F = np.full((5616,26), -1, dtype=np.int16)
F[:,list(frame)] = np.array(frames)
known = set(frame)
while len(known) < 26:
    old = len(known)
    for x,y in combinations(sorted(known), 2):
        z = int(T[x,y])
        if z >= 0 and z not in known:
            F[:,z] = T[F[:,x], F[:,y]]
            known.add(z)
    assert len(known) > old
assert np.all(np.sort(F,axis=1) == np.arange(26))
for j,pts in enumerate(lp):
    for i in pts:
        assert np.isin((F[:,i] - (F[:,13+j]-13)) % 13, list(D)).all()
P = np.left_shift(np.uint16(1), F[:,:13].astype(np.uint16))
L = np.left_shift(np.uint16(1), (F[:,13:]-13).astype(np.uint16))
positions = [list(bits(i)) for i in range(8192)]
def images(perms, m):
    if not m:
        return np.zeros(len(perms), dtype=np.uint16)
    return np.bitwise_or.reduce(perms[:,positions[m]], axis=1)

base = [mask(ls) << 13 for ls in pl] + [mask(ps) for ps in lp]
constraints = set()
original_paths = 0
def original(path, avail):
    global original_paths
    if len(path) == 6:
        p,l,q,h,r,j = path
        pm = mask(int(T[x,y]) for x,y in combinations((l,h,j),2))
        lm = mask(int(T[x,y])-13 for x,y in combinations((p,q,r),2))
        constraints.add((pm,lm))
        original_paths += 1
        return
    v = path[-1]
    for w in bits(base[v] & avail):
        original(path+(w,), avail & ~(base[v] | (1 << v)))
for i in range(13):  # Exactly one orientation starts at a point.
    original((i,), U ^ (1 << i))
assert (mask([1,2,3]), mask([12,0,1])) in constraints
print("unfilled unoriented P6s, distinct hit constraints:", original_paths, len(constraints))

def filled_sides(neighborhoods):
    tab = [[0]*13]
    for m in range(1,8192):
        t = m & -m
        row = tab[m ^ t].copy()
        vs = neighborhoods[t.bit_length()-1]
        clique = mask(vs)
        for v in vs:
            row[v] |= clique ^ (1 << v)
        tab.append(row)
    return tab
point_edges = filled_sides(lp)  # indexed by selected lines
line_edges = filled_sides(pl)   # indexed by selected points

def has_p6(adj):
    closed = [s | (1 << v) for v,s in enumerate(adj)]
    def extend(v, avail, n):
        choices = adj[v] & avail
        if n == 5:
            return bool(choices)
        nxt = avail & ~closed[v]
        while choices:
            t = choices & -choices
            if extend(t.bit_length()-1, nxt, n+1):
                return True
            choices ^= t
        return False
    return any(extend(v, U ^ (1 << v), 1) for v in range(26))

triples = list(combinations(range(26),3))
def dom3(adj):
    c = [s | (1 << v) for v,s in enumerate(adj)]
    return any((c[x] | c[y] | c[z]) == U for x,y,z in triples)

orbit_counts = [0]*4
labeled_counts = [0]*4
def record(stage, w):
    orbit_counts[stage] += 1
    labeled_counts[stage] += w

pm_seen = np.zeros(8192, dtype=bool)
all_masks = np.arange(8192, dtype=np.uint16)
survivors = []
free_hist, survivor_hist = Counter(), Counter()
point_reps = 0
for a in range(8192):
    if pm_seen[a]:
        continue
    ap = images(P, a)
    pm_seen[ap] = True
    stab = L[ap == a]
    point_reps += 1
    possible = np.ones(8192, dtype=bool)
    for required in {lm for pm,lm in constraints if not (pm & a)}:
        possible &= (all_masks & required) != 0
    right = [base[13+j] | (s << 13) for j,s in enumerate(line_edges[a])]
    lm_seen = np.zeros(8192, dtype=bool)
    subtotal = 0
    for b in range(8192):
        if lm_seen[b]:
            continue
        bp = images(stab, b)
        lm_seen[bp] = True
        joint_stab = int(np.count_nonzero(bp == b))
        w, rem = divmod(5616, joint_stab)
        assert not rem
        subtotal += w
        record(0,w)
        if not possible[b]:
            continue
        record(1,w)
        adj = [base[i] | s for i,s in enumerate(point_edges[b])] + right
        if has_p6(adj):
            continue
        record(2,w)
        size = a.bit_count() + b.bit_count()
        free_hist[size] += 1
        if not dom3(adj):
            record(3,w)
            survivor_hist[size] += 1
            survivors.append((a,b))
    assert subtotal == 8192 * (5616 // len(stab))
assert labeled_counts[0] == 2**26
print("point subset orbits:", point_reps)
print("stages: all / hit every original P6 / P6-free after edits / P6-free without dominating triple")
print("orbit counts:", orbit_counts, "labeled counts:", labeled_counts)
print("P6-free orbits by total fills:", sorted(free_hist.items()))
print("survivor orbits by total fills:", sorted(survivor_hist.items()))
if len(survivors) <= 150:
    print("surviving (point,line) mask representatives:", survivors)
else:
    raw = b''.join(struct.pack('<HH',a,b) for a,b in survivors)
    print("surviving mask pairs, <HH records, zlib then base85:",
          base64.b85encode(zlib.compress(raw,9)).decode())
```
