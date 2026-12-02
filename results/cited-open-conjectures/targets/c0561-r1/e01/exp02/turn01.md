```python
from itertools import combinations
from random import Random
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

n = 11
ball = np.array([x for x in range(1 << n) if x.bit_count() <= 4], dtype=np.int32)
assert len(ball) == 562
seeds = (110401, 110402, 110403, 110404)
orient = (0, 1, 512, 3, 0x104, 0x49, 0x249, 0x155, 0x333)
five = list(combinations(range(n), 5))
coords = np.array(five, dtype=np.int32)
u = np.arange(1 << n, dtype=np.int32)
rows = np.arange(len(five))
changed = [rows[(coords == b).any(axis=1)] for b in range(n)]
trace = np.zeros((len(u), len(five)), dtype=np.uint8)
for j in range(5):
    trace |= (((u[:, None] >> coords[:, j]) & 1) << j).astype(np.uint8)

def recount(host):
    cells = trace[host] + (32 * rows).astype(np.int32)
    return np.bincount(cells.ravel(), minlength=32*len(five)).reshape(-1, 32).astype(np.int16)

strict = (u[:, None] & u[None, :]) == u[:, None]
np.fill_diagonal(strict, False)

def width_and_antichain(v):
    edge = strict[np.ix_(v, v)]
    mate = maximum_bipartite_matching(csr_matrix(edge), perm_type="column")
    matched = np.flatnonzero(mate >= 0)
    assert len(np.unique(mate[matched])) == len(matched)
    assert edge[matched, mate[matched]].all()
    inverse = np.full(len(v), -1, dtype=np.int32)
    inverse[mate[matched]] = matched
    left = mate < 0
    right = np.zeros(len(v), dtype=bool)
    frontier = np.flatnonzero(left)
    while len(frontier):
        new = edge[frontier].any(axis=0) & ~right
        if not new.any():
            break
        right |= new
        frontier = inverse[new]
        assert (frontier >= 0).all()
        left[frontier] = True
    a = v[left & ~right]
    assert len(a) == len(v) - len(matched)
    assert not strict[np.ix_(a, a)].any()
    return len(a), a

seen = set()
hit_width = 330

def evaluate(host, seed, step):
    global hit_width
    widths = []
    for mask in orient:
        v = np.sort(host ^ mask)
        seen.add(v.tobytes())
        w, a = width_and_antichain(v)
        widths.append(w)
        if w > hit_width:
            # Independent certificate using global intersection masks, not the trace table.
            masks = sorted(map(int, a))
            assert all((x & y) not in (x, y) for x, y in combinations(masks, 2))
            missing = []
            for s in five:
                sm = sum(1 << b for b in s)
                observed = {x & sm for x in masks}
                missing.append(next(t for t in range(1 << n)
                                    if (t & sm) == t and t not in observed))
            hit_width = w
            print("COUNTEREXAMPLE seed/step/xor/width:", seed, step, mask, w)
            print("Antichain (bit 0 = element 1):", masks)
            print("Missing global masks in lexicographic five-set order:", missing, flush=True)
    return widths

base = evaluate(ball, None, 0)
assert base[0] == 330
print("XOR masks:", orient, "baseline widths:", base, flush=True)
all_results = []
for seed in seeds:
    rng = Random(seed)
    host = ball.copy()
    have = set(map(int, host))
    counts = recount(host)
    zeros = (counts == 0).sum(axis=1)
    accepted = proposals = 0
    results = []
    while accepted < 256:
        proposals += 1
        i = rng.randrange(len(host))
        b = rng.randrange(n)
        x = int(host[i])
        y = x ^ (1 << b)
        if y in have:
            continue
        r = changed[b]
        old, new = trace[x, r], trace[y, r]
        z = zeros[r] + (counts[r, old] == 1) - (counts[r, new] == 0)
        if (z == 0).any():
            continue
        counts[r, old] -= 1
        counts[r, new] += 1
        zeros[r] = z
        host[i] = y
        have.remove(x)
        have.add(y)
        accepted += 1
        if accepted % 16 == 0:
            direct = recount(host)
            assert len(have) == 562 and np.array_equal(counts, direct)
            assert np.array_equal(zeros, (direct == 0).sum(axis=1)) and zeros.min() >= 1
            results.append(evaluate(host, seed, accepted))
    a = np.array(results)
    all_results.append(a)
    print("seed:", seed, "proposals:", proposals, "accepted:", accepted,
          "final words outside starting ball:", sum(x.bit_count() > 4 for x in have))
    print("  identity widths, steps 16..256:", a[:, 0].tolist())
    print("  min/max by XOR:", list(zip(a.min(axis=0).tolist(), a.max(axis=0).tolist())))
    print("  final widths:", a[-1].tolist(), flush=True)

a = np.stack(all_results)
print("post-start tests:", a.size, "distinct oriented hosts including baseline:", len(seen))
print("post-start width range:", int(a.min()), int(a.max()),
      "minimum matching:", 562 - int(a.max()),
      "number exceeding 330:", int((a > 330).sum()))
```
