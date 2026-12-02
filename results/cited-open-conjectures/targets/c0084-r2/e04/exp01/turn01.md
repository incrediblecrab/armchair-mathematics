```python
import numpy as np
from collections import Counter

def search(n):
    # Signed letters in Bruhat order have ranks 0,...,2n-1; negation reverses ranks.
    last = 2*n - 1
    N = n * (1 << n)
    R = n*n
    a = np.arange(n, dtype=np.int16)
    masks = np.arange(1 << n, dtype=np.int16)
    sets = np.where((masks[:, None] >> a) & 1, last-a, a)
    sorted_sets = np.sort(sets, axis=1)
    sign_le = (sorted_sets[:, None, :] >= sorted_sets[None, :, :]).all(axis=2)
    lifts = np.array([
        [row[j]] + sorted(np.delete(row, j), reverse=True)
        for row in sets for j in range(n)
    ], dtype=np.int16)
    ids = np.arange(N)
    first = lifts[:, 0]
    ideal = ((first[:, None] >= first[None, :])
             & sign_le[(ids//n)[:, None], (ids//n)[None, :]])  # ideal[w,x]

    refs = []
    for i in range(n):
        t = np.arange(2*n, dtype=np.int16)
        t[i], t[last-i] = last-i, i
        refs.append(t)
        for j in range(i+1, n):
            for b in (j, last-j):
                t = np.arange(2*n, dtype=np.int16)
                t[[i, b, last-i, last-b]] = [b, i, last-b, last-i]
                refs.append(t)
    assert len(refs) == R
    raw = np.asarray(refs)[:, lifts].transpose(1, 0, 2)  # actual t*m(F), unsorted
    absolute = np.minimum(raw, last-raw)
    newmask = np.sum((raw >= n).astype(np.int16) << absolute, axis=2)
    target = (n*newmask + absolute[:, :, 0]).astype(np.intp)

    def length(p):
        L = np.sum(p >= n, axis=-1, dtype=np.int16)
        for i in range(n):
            for j in range(i+1, n):
                L += p[..., i] > p[..., j]
                L += p[..., i] > last-p[..., j]
        return L

    L = length(lifts)
    rawL = length(raw)
    up = rawL > L[:, None]
    maximal = (raw == lifts[target]).all(axis=2)
    eligible = up & maximal
    cover = rawL == L[:, None]+1
    first_change = raw[:, :, 0] != first[:, None]
    signs_change = newmask != (ids//n)[:, None]
    both = first_change & signs_change
    hidden_move = up & ~maximal & both
    assert np.all((target == ids[:, None]).sum(axis=1) == (n-1)*(n-2)//2)
    assert np.array_equal((rawL < L[:, None]).sum(axis=1), L)
    assert np.all(ideal[target, ids[:, None]][up])

    def window(p):
        return tuple(v+1 if v < n else v-2*n for v in map(int, p))

    counts = Counter()
    histogram = Counter()
    best = None
    for w in range(N):
        inside = ideal[w]
        d = inside[target].sum(axis=1, dtype=np.int16)
        assert d[w] == L[w] and np.all(d[inside] >= L[w])
        zero = inside & (d == L[w])
        pos = inside & (d > L[w])
        counts["comparable"] += int(inside.sum())
        counts["zero"] += int(zero.sum())
        if not pos.any():
            continue
        # A witness anywhere in the full interval gives one at its coset maximum.
        critical = np.flatnonzero(zero & ideal[pos].any(axis=0))
        if not critical.size:
            continue
        counts["critical"] += len(critical)
        counts["tops_with_critical_start"] += 1
        pos_end = pos[target[critical]]
        det = eligible[critical] & pos_end
        hid = hidden_move[critical] & pos_end
        h = hid.any(axis=1)
        k = det.sum(axis=1)
        single_component_only = (k > 0) & ~(det & both[critical]).any(axis=1)
        counts["failure"] += int((k == 0).sum())
        counts["critical_without_cover_detector"] += int((~(det & cover[critical]).any(axis=1)).sum())
        counts["hidden_both_nonmaximal"] += int(h.sum())
        counts["hidden_with_only_single_component_detectors"] += int((h & single_component_only).sum())
        counts["hidden_with_unique_detector"] += int((h & (k == 1)).sum())
        histogram.update(map(int, k))

        for b, x in enumerate(critical):
            key = (bool(k[b]), not bool(h[b]), int(k[b]), not bool(single_component_only[b]),
                   int(L[w]), int(L[x]), w, int(x))
            if best is not None and key >= best[0]:
                continue
            z = np.flatnonzero(pos & ideal[:, x])[0]
            eligible_rows = []
            for t in np.flatnonzero(eligible[x] & inside[target[x]]):
                y = target[x, t]
                eligible_rows.append((window(raw[x,t]), int(rawL[x,t]), int(d[y])))
            hidden_rows = []
            for t in np.flatnonzero(hid[b]):
                y = target[x, t]
                hidden_rows.append((window(raw[x,t]), int(rawL[x,t]), int(d[y]), window(lifts[y])))
            best = (key, dict(w=window(lifts[w]), L=int(L[w]), x=window(lifts[x]),
                              lx=int(L[x]), dx=int(d[x]), witness=window(lifts[z]),
                              witness_degree=int(d[z]), hidden_actual_length_degree_max=hidden_rows,
                              eligible_actual_length_degree=eligible_rows))

    print("B", n, "flags", N, "counts", dict(sorted(counts.items())),
          "detector_count_histogram", dict(sorted(histogram.items())), flush=True)
    if best is not None:
        print("selected failure or closest near miss:", best[1], flush=True)

for n in (7, 8):
    search(n)
```
