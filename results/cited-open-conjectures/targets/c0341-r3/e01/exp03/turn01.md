```python
from collections import Counter, defaultdict, deque
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
import numpy as np

# Pair order: incoming fibre 01, outgoing fibre 23, then 02,03,12,13.
bits = np.array([[(m >> i) & 1 for m in range(16)] for i in range(4)],
                dtype=np.int64)
pairs = [(0,1), (2,3), (0,2), (0,3), (1,2), (1,3)]
overlap = np.array([bits[i] * bits[j] for i,j in pairs])
base = np.vstack((np.ones(16, dtype=np.int64), bits))

# Enumerate exact LP vertices. The 16 variables are palette masses.
# A length 1,2,3,4,5 imposes respectively t=0, t>=1, t<=1, true, true.
# An active t=0 only sets some nonnegative atoms to zero. Thus the only
# extra basis rows needed are subsets of the four cross-overlaps set to 1.
def basis_points(A, b, cols):
    n = len(b)
    H = np.empty((len(cols), n, n+1), dtype=np.int64)
    H[:,:,:n] = A[:,cols].transpose(1,0,2)
    H[:,:,n] = b
    prev = np.ones(len(cols), dtype=np.int64)
    for k in range(n):
        nz = H[:,k:,k] != 0
        keep = nz.any(axis=1)
        if not keep.any():
            return []
        H, cols, prev, nz = H[keep], cols[keep], prev[keep], nz[keep]
        i = np.arange(len(H))
        j = k + nz.argmax(axis=1)
        H[i,k], H[i,j] = H[i,j].copy(), H[i,k].copy()
        row = H[:,k,:].copy()
        pivot = row[:,k].copy()
        # Fraction-free Gauss-Jordan. All entries are minors of order <=9;
        # Hadamard bounds even the RHS minors by 7*3**8.
        Z = pivot[:,None,None]*H - H[:,:,k,None]*row[:,None,:]
        assert not np.any(Z % prev[:,None,None])
        Z //= prev[:,None,None]
        Z[:,k,:] = row
        H, prev = Z, pivot
    den = np.abs(prev)
    num = H[:,:,-1] * np.sign(prev[:,None])
    keep = (num >= 0).all(axis=1)
    cols, num, den = cols[keep], num[keep], den[keep]
    assert np.array_equal(np.einsum('ibj,bj->bi', A[:,cols], num), den[:,None]*b)
    vals = np.einsum('ibj,bj->bi', overlap[:,cols], num)
    rows = np.column_stack((den, vals))
    rows //= np.gcd.reduce(rows, axis=1)[:,None]
    return map(tuple, np.unique(rows, axis=0).tolist())

points = set()
for size in range(5):
    for J in combinations(range(2,6), size):
        A = np.vstack((base, overlap[list(J)]))
        b = np.array([5,2,2,2,2] + [1]*size)
        cols = np.array(list(combinations(range(16), len(b))))
        for i in range(0, len(cols), 1024):
            points.update(basis_points(A, b, cols[i:i+1024]))
P = np.array(sorted(points))
print("Distinct exact six-overlap basis images:", len(P), flush=True)

def hull(points):
    pts = sorted(set(points))
    if len(pts) <= 1:
        return tuple(pts)
    def half(seq):
        h = []
        for x,y in seq:
            while len(h) >= 2:
                (a,b),(c,d) = h[-2:]
                if (c-a)*(y-b) > (d-b)*(x-a):
                    break
                h.pop()
            h.append((x,y))
        return h[:-1]
    return tuple(half(pts) + half(reversed(pts)))

rel, polygons, ids = {}, [], {}
for lengths in product(range(1,5), repeat=4):
    ok = np.ones(len(P), dtype=bool)
    for j,L in enumerate(lengths):
        v, d = P[:,3+j], P[:,0]
        if L == 1: ok &= v == 0
        if L == 2: ok &= v >= d
        if L == 3: ok &= v <= d
    xy = np.unique(P[ok,:3], axis=0).tolist()
    poly = hull((F(x,d), F(y,d)) for d,x,y in xy)
    if poly not in ids:
        ids[poly] = len(polygons)
        polygons.append(poly)
    rel[lengths] = ids[poly]
print("Cross-length classes:", len(rel), "distinct LP polygons:", len(polygons),
      "by vertex count:", sorted(Counter(map(len, polygons)).items()), flush=True)

bounds = {1:(0,0), 2:(1,2), 3:(0,1), 4:(0,2), 5:(0,2)}
@cache
def transfer(r, lo, hi, L):
    p = polygons[r]
    ys = [y for x,y in p if lo <= x <= hi]
    for (x,y),(u,v) in zip(p, p[1:]+p[:1]):
        for t in (lo,hi):
            if min(x,u) < t < max(x,u):
                ys.append(y + (v-y)*(t-x)/(u-x))
    if ys:
        a, b = max(min(ys), bounds[L][0]), min(max(ys), bounds[L][1])
        if a <= b:
            return a,b
    return None

# E,O are shortest simple boundary-to-boundary path lengths of each
# parity, saturated at 4,5. An added return path has length at least 2,
# so these sentinels cannot create a spurious odd cycle shorter than 7.
@cache
def arcs(E,O):
    out = {}
    dist = (E,O)
    count = 0
    for u,v,w,z,L in product(range(1,6), repeat=5):
        if any(s in (3,5) for s in (u+v+L, w+z+L, u+v+w+z)):
            continue
        if any(s + dist[1-(s%2)] < 7 for s in (u+w,v+z,u+L+z,v+L+w)):
            continue
        paths = (L,u+v,w+z,u+E+z,u+O+z,v+E+w,v+O+w)
        e = min([4] + [s for s in paths if s%2 == 0])
        o = min([5] + [s for s in paths if s%2 == 1])
        r = rel[tuple(min(t,4) for t in (u,v,w,z))]
        out.setdefault((e,o,r,L), (u,v,w,z,L))
        count += 1
    return out, count

def search():
    witness, queue = {}, deque()
    for L,(lo,hi) in bounds.items():
        state = (4 if L%2 else L, L if L%2 else 5, lo, hi)
        if state not in witness:
            witness[state] = (L,)
            queue.append(state)
    transitions = 0
    while queue:
        s = queue.popleft()
        E,O,lo,hi = s
        options, count = arcs(E,O)
        transitions += count
        for (e,o,r,L),tile in options.items():
            dest = transfer(r,lo,hi,L)
            if dest is None:
                print("EMPTY. Initial fibre and successive (02,03,12,13,23) lengths:",
                      witness[s]+(tile,))
                print("Incoming state:", s, "cross polygon:", polygons[r],
                      "outgoing fibre bound:", bounds[L])
                return
            t = (e,o,*dest)
            if t not in witness:
                witness[t] = witness[s]+(tile,)
                queue.append(t)
                if len(witness) >= 1200:
                    print("State limit, not a closure:", t, "witness:", witness[t])
                    return
    print("CLOSED with no empty interval. States:", len(witness),
          "girth-legal labelled extensions checked:", transitions,
          "maximum shortest witness in tiles:", max(map(len,witness.values()))-1)
    grouped = defaultdict(set)
    for E,O,lo,hi in witness:
        grouped[E,O].add((lo,hi))
    for key, values in sorted(grouped.items()):
        print("E,O =", key, "reachable overlap intervals:",
              " ".join(f"[{a},{b}]" for a,b in sorted(values)))
search()
```
