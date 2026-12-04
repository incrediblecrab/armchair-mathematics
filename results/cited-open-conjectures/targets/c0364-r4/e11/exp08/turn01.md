```python
from collections import Counter, defaultdict
from itertools import combinations_with_replacement
from tempfile import NamedTemporaryFile
import numpy as np

# Index partitions of the sizes needed for one rectangle-fat-hook product.
W = 8
groups = defaultdict(list)
for inc in combinations_with_replacement(range(2 * W + 1), 6):
    groups[sum(inc)].append(inc[::-1])
groups = {s: np.asarray(g, dtype=np.int16) for s, g in groups.items()}

specs = [(a, u, p, v, h-p)
         for h in (3, 4, 5) for p in range(1, h)
         for u in range(2, W+1) for v in range(1, u)
         for a in range(1, W+1)]
gap_id, gap_list = {}, []
def bit(g):
    if g not in gap_id:
        gap_id[g] = len(gap_list)
        gap_list.append(g)
    return 1 << gap_id[g]

sizes, masks, revmasks, boxes = [], [], [], []
jt_audits = 0
for a, u, p, v, q in specs:
    F = np.array([u]*p + [v]*q + [0]*(6-p-q), dtype=np.int16)
    S = int(sum(F)) + 2*a
    E = groups[S]
    # Two horizontal strips F -> X -> E. Each X_i independently ranges
    # from lo_i to hi_i before its total size is imposed.
    lo = np.maximum(F, np.column_stack((E[:, 1:], np.zeros(len(E), dtype=np.int16))))
    hi = np.minimum(E, np.r_[2*W, F[:-1]])
    d = hi - lo
    # Jacobi-Trudi: h_a^2 - h_(a-1) h_(a+1). At most three intervals
    # have positive length. Their middle coefficient minus its neighbor
    # is the SL2 triangle indicator (even perimeter is automatic here).
    ok = ((d.min(axis=1) >= 0) &
          (2*d.max(axis=1) <= d.sum(axis=1)) &
          (d.sum(axis=1) % 2 == 0))

    # Independently evaluate both Pieri terms on the entire width-3 subgrid.
    if max(a, u) <= 3:
        for j in np.flatnonzero(d.min(axis=1) >= 0):
            poly = [1]
            for k in d[j]:
                k = int(k)
                if k:
                    nxt = [0]*(len(poly)+k)
                    for i, c in enumerate(poly):
                        for t in range(k+1):
                            nxt[i+t] += c
                    poly = nxt
            mid = int(F.sum()) + a - int(lo[j].sum())
            coeff = ((poly[mid] if 0 <= mid < len(poly) else 0)
                     - (poly[mid-1] if 1 <= mid <= len(poly) else 0))
            assert coeff == int(ok[j])
            jt_audits += 1

    direct = dual = 0
    for g in (E[ok, :-1] - E[ok, 1:]).tolist():
        g = tuple(g)
        direct |= bit(g)
        dual |= bit(g[::-1])
    sizes.append(S)
    masks.append(direct)
    revmasks.append(dual)
    # Weyl singleton bounds, used only for diagnostics, not the base count.
    f = F.tolist()
    lower = [max(f[i], a+f[i+4] if i < 2 else 0) for i in range(6)]
    upper = [min(f[i]+a, f[i-2] if i >= 2 else 2*W) for i in range(6)]
    boxes.append((lower, upper))

def recover(g, size):
    last, rem = divmod(size - sum((i+1)*v for i, v in enumerate(g)), 6)
    assert rem == 0 and last >= 0
    return tuple(last + sum(g[i:]) for i in range(6))

by_residue = defaultdict(list)
for i, s in enumerate(sizes):
    by_residue[s % 6].append(i)

hits, base_labels = [], []
stats, bound_stats, examples = Counter(), Counter(), {}
tested = ordered = 0
for i, S in enumerate(sizes):
    for j in by_residue[-S % 6]:
        if j < i:
            continue
        tested += 1
        ordered += 1 + (j != i)
        # Complement reverses the five adjacent differences. Fixed totals
        # and S+sizes[j]=6L then force E_k + E*_(5-k) = L exactly.
        match = masks[i] & revmasks[j]
        if match.bit_count() != 3:
            continue
        L = (S + sizes[j]) // 6
        labels = []
        while match:
            b = match & -match
            labels.append(recover(gap_list[b.bit_length()-1], S))
            match ^= b
        labels.sort()
        A, B, C = labels
        x = tuple(b-a for a, b in zip(A, B))
        y = tuple(c-a for a, c in zip(A, C))
        k = next(k for k in range(6) if x[k])
        kind = "collinear" if all(x[k]*v == y[k]*u for u, v in zip(x,y)) else "noncollinear"
        low1, up1 = boxes[i]
        low2, up2 = boxes[j]
        widths = [min(up1[k], L-low2[5-k]) - max(low1[k], L-up2[5-k])
                  for k in range(6)]
        assert min(widths) >= 0
        dim_bound = max(0, sum(w > 0 for w in widths)-1)
        hits.append((i,j))
        base_labels.append(labels)
        stats[kind] += 1
        bound_stats[kind, dim_bound] += 1
        if kind not in examples or dim_bound > examples[kind][0]:
            examples[kind] = (dim_bound, specs[i], specs[j], L, labels)

print("product specs:", len(specs), "direct Jacobi-Trudi audits:", jt_audits)
print("size-compatible pairs (up to exchanging channels / ordered):", tested, ordered)
print("three-label pairs up to channel exchange:", dict(stats))
print("three-label ordered pairs:", sum(1+(i!=j) for i,j in hits))
print("singleton dimension upper bounds:", sorted(bound_stats.items()))
print("examples (bound, (a,u,p,v,q), (b,w,s,z,t), L, labels):", examples)
with NamedTemporaryFile(prefix="ktt_fathook_", suffix=".npz", delete=False) as out:
    np.savez_compressed(out, specs=np.array(specs, dtype=np.int16),
                        pairs=np.array(hits, dtype=np.int16),
                        labels=np.array(base_labels, dtype=np.int16))
    print("base-search artifact:", out.name)
```
