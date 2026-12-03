```python
import itertools
import numpy as np

v = np.arange(8)
bits = ((np.arange(256)[:, None] >> v) & 1).astype(np.int16)
axes = np.array([0xaa, 0xcc, 0xf0])
H = [m for m in range(256) if all((m & a).bit_count() % 2 == 0
                                   for a in (255, 0xaa, 0xcc, 0xf0))]
idx = {p: i for i, p in enumerate(H)}
planes = sorted({tuple(sorted((0, a, b, a ^ b)))
                 for a, b in itertools.combinations(H[1:], 2)})
assert (len(H), len(planes)) == (16, 35)

# In a four-site face with total t and x,y margins r,s, eliminate
# the (1,1) entry. What remains are intervals on r,s,r+s,r-s.
def face(c, t):
    a, b, f, e = c.T
    return (np.maximum(0, t-a-f), np.minimum(t, b+e),
            np.maximum(0, t-a-b), np.minimum(t, f+e),
            t-a, t+e, -f, b)

def feasible(c, d, p=None):
    if p is None:
        den, p = 1, 0
        valid = np.ones(len(c), dtype=bool)
    else:
        den = 2
        valid = (c >= bits[p]).all(axis=1)
        c = (c-bits[p]) // 2
    total = (3*d-p.bit_count()) // den
    px, py, pz = [(p & int(a)).bit_count() for a in axes]
    hit = np.zeros(len(c), dtype=bool)
    # A constant coordinate is impossible: each of the two rows of
    # that face has <2d terms and must contribute a multiple of d.
    for k in (1, 2):
        t = (k*d-pz) // den
        A = face(c[:, :4], total-t)
        B = face(c[:, 4:], t)
        for i, j in itertools.product((1, 2), repeat=2):
            x, y = (i*d-px)//den, (j*d-py)//den
            u, U, w, W, s, S, f, F = tuple(
                op(A[l], target-B[l ^ 1])
                for l, (op, target) in enumerate((
                    (np.maximum,x), (np.minimum,x),
                    (np.maximum,y), (np.minimum,y),
                    (np.maximum,x+y), (np.minimum,x+y),
                    (np.maximum,x-y), (np.minimum,x-y))))
            # Eliminate the integer y-margin of the first face.
            lo = np.maximum.reduce((u, w+f, s-W, (s+f+1)//2))
            hi = np.minimum.reduce((U, S-w, W+F, (S+F)//2))
            hit |= (lo <= hi) & (w <= W) & (s <= S) & (f <= F)
        if hit.all():
            break
    return hit & valid

# Independently audit the feasibility test by enumerating every
# selection and taking the upward closure in the d=4 capacity box.
grid = np.indices((4,)*8, dtype=np.int16).reshape(8,-1).T
ok = ((grid.sum(1) == 12) &
      ((grid @ bits[axes].T) % 4 == 0).all(1))
par = (grid[ok] % 2) @ (1 << v)
truth = np.zeros(len(grid), dtype=np.uint32)
truth[ok] = np.array([1 << idx[m] for m in par], dtype=np.uint32)
truth = truth.reshape((4,)*8)
for a in range(8):
    np.bitwise_or.accumulate(truth, axis=a, out=truth)
truth = truth.ravel()
assert np.array_equal(feasible(grid, 4), truth != 0)
for i, p in enumerate(H):
    assert np.array_equal(feasible(grid, 4, p), ((truth >> i) & 1) != 0)
print("Face feasibility audited on all 65536 d=4 boxes and all 16 parities.", flush=True)

# The 48 cube symmetries preserve the projected condition at fixed
# length 3d and permute the unrestricted vertex-tag assignments.
weight = 1 << (6*v)
actions = []
for perm in itertools.permutations(range(3)):
    image = sum(((v >> perm[j]) & 1) << j for j in range(3))
    actions.extend(weight[image ^ flip] for flip in range(8))
actions = np.stack(actions, axis=1)
front = np.zeros((1,8), dtype=np.int16)
all_planes = (1 << 35)-1
keep = {p: np.uint64(sum(1 << j for j, P in enumerate(planes) if p not in P))
        for p in H}

for d in (2, 4, 8, 16, 32, 64):
    h = 64//d
    examined = survived = 0
    keys = []
    for start in range(0, len(front), 64):
        parent = front[start:start+64]
        orbit = 48 // ((parent @ actions) == (parent @ weight)[:,None]).sum(1)
        child = 2*parent[:,None,:] + bits
        base = h*child.sum(2)
        rows, masks = np.nonzero((base <= 383) & (383 <= base+8*(h-1)))
        c = child[rows, masks]
        examined += int(orbit[rows].sum())
        if not len(c):
            continue
        if d < 64:
            live = ~feasible(c, d)
        else:
            unhit = np.full(len(c), all_planes, dtype=np.uint64)
            for p in H:
                active = np.flatnonzero(unhit)
                if not len(active):
                    break
                hits = active[feasible(c[active], d, p)]
                unhit[hits] &= keep[p]
            live = unhit != 0
            if live.any():
                n = np.flatnonzero(live)[0]
                plane_id = (int(unhit[n]) & -int(unhit[n])).bit_length()-1
                print("CANDIDATE vertices x+2y+4z, capacities", c[n].tolist(),
                      "disjoint plane", planes[plane_id], flush=True)
                raise SystemExit
        survived += int(orbit[rows[live]].sum())
        if live.any():
            keys.append(np.unique((c[live] @ actions).min(1)))
    codes = np.unique(np.concatenate(keys)) if keys else np.empty(0, dtype=np.int64)
    front = ((codes[:,None] >> (6*v)) & 63).astype(np.int16)
    print("d", d, "length-compatible labelled extensions", examined,
          "surviving labelled prefixes", survived, "surviving orbits", len(front),
          flush=True)
print("q=64 constant-tag Boolean cube: no avoiding capacity/tag assignment.")
```
