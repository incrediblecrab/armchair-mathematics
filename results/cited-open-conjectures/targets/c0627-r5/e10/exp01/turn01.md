```python
from itertools import product, combinations_with_replacement
import numpy as np

targets = (135, 162, 189)
misses = [(z, U) for z in range(27) for U in range(15)
          if U >= 14 - (47 + z) // 9
          and not any(0 <= L - 18*j <= z
                      for L in targets for j in range(U + 1))]
print("18-block misses (z,U):", misses)

groups = {}
for z, U in misses:
    canonical = set()
    for d in combinations_with_replacement(range(3), 7):
        if sum(d) != 14 - U:
            continue
        base = [(26, 26 - 9*di) for di in d]
        slack = 47 + z - 9*sum(d)
        assert slack in (0, 1)
        for dec in (range(14) if slack else [-1]):
            pairs = [list(p) for p in base]
            if dec >= 0:
                pairs[dec//2][dec%2] -= 1
            p = tuple(sorted(tuple(sorted(ab, reverse=True)) for ab in pairs))
            assert sum(a+b for a,b in p) + z == 371 - 54
            assert sum(b//9 for a,b in p) == U
            canonical.add(p)
    for p in canonical:
        assert all(a//3 == 8 for a,b in p)
        ds = tuple(sorted((8-b//3)//3 for a,b in p))
        assert sorted(b//3 for a,b in p) == sorted(8-3*d for d in ds)
        groups.setdefault((z//3, ds), []).append((z, p))
    print("z", z, "canonical profiles:", len(canonical))

# For fixed w and h=Aw mod 3 the attainable scaled side lengths are
# 2*sum(w)+3*s, with s=sum_i[u_i+((u_i-h_i) mod 3)].
H = np.array(list(product(range(3), repeat=7)), dtype=np.int16)
place = 3**np.arange(6, -1, -1, dtype=np.int32)
neg = ((-H) % 3) @ place
print("distinct effective profiles:", len(groups))
for (Z, ds), ps in sorted(groups.items()):
    bits = np.ones(len(H), dtype=np.uint32)
    for i, d in enumerate(ds):
        before = bits
        bits = np.zeros_like(before)
        for u in range(3-d):
            shift = (u + (u-H[:, i]) % 3).astype(np.uint32)
            bits |= before << shift
    hit = []
    for W in range(15):
        mask = sum(1 << s for s in range(29)
                   if any(0 <= L//3 - 2*W - 3*s <= Z for L in targets))
        hit.append((bits & np.uint32(mask)) != 0)
    # Columns surviving both possible nonzero single-site coefficients.
    C = np.flatnonzero(~(hit[1] | hit[2][neg]))
    n = len(C)
    adj = np.zeros((n, n), dtype=bool)
    for i in range(0, n, 32):
        a, b = H[C[i:i+32], None, :], H[C][None, :, :]
        plus, minus = ((a+b) % 3) @ place, ((a-b) % 3) @ place
        adj[i:i+32] = ~(hit[2][plus] | hit[4][neg[plus]]
                        | hit[3][minus] | hit[3][neg[minus]])
    assert np.array_equal(adj, adj.T)
    loops = int(np.trace(adj))
    edges = (int(adj.sum()) - loops)//2
    core = None
    if not loops:
        keep = np.arange(n)
        while len(keep):
            nxt = keep[adj[np.ix_(keep, keep)].sum(axis=1) >= 6]
            if len(nxt) == len(keep):
                break
            keep = nxt
        core = len(keep)
    print("Z", Z, "d", ''.join(map(str, ds)), "profiles", len(ps),
          "single-survivors", n, "compatible-edges", edges,
          "loops", loops, "6-core", core, flush=True)
```
