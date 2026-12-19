```python
from collections import Counter
from functools import cache

# Columns are the images of the simple roots. Append s_i on the right.
A = ((2, -1, 0), (-1, 2, -1), (0, -3, 2))
E = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
def append_matrix(M, i):
    return tuple(tuple(M[j][k] - A[i][j]*M[i][k] for k in range(3))
                 for j in range(3))

index = {E: 0}
mat, word, length, parent, right = [E], [()], [0], [-1], [None]
levels = [[0]]
for n in range(40):
    new = []
    for v in levels[n]:
        row = []
        for s in range(3):
            M = append_matrix(mat[v], s)
            h = index.get(M)
            if h is None:
                h = index[M] = len(mat)
                mat.append(M)
                word.append(word[v] + (s,))
                length.append(n+1)
                parent.append(v)
                right.append(None)
                new.append(h)
            row.append(h)
        right[v] = tuple(row)
    levels.append(new)
totals = [sum(map(len, levels[:n+1])) for n in (20, 30, 40)]
print("BFS totals through 20,30,40:", totals, flush=True)
assert totals == [505, 1117, 1969]

# For v=p*s, deletions are p and d*s for ALL one-letter deletions d of p.
down, covers = [()], [()]
for v in range(1, len(mat)):
    p, s = parent[v], word[v][-1]
    ds = (p,) + tuple(right[d][s] for d in down[p])
    assert len(set(ds)) == length[v]
    assert all(length[d] < length[v] and (length[v]-length[d]) % 2 for d in ds)
    down.append(ds)
    covers.append(tuple(d for d in ds if length[d]+1 == length[v]))

@cache
def le(x, v):
    if length[x] >= length[v]:
        return x == v
    for s in reversed(word[v]):
        h = right[x][s]
        if length[h] < length[x]:
            x = h
    return x == 0

def embedding(x, v):
    positions = []
    for i in range(length[v]-1, -1, -1):
        h = right[x][word[v][i]]
        if length[h] < length[x]:
            positions.append(i+1)
            x = h
    assert x == 0
    return positions[::-1]

@cache
def subleading_R(x, v):
    # [t^(d-1)] R_{x,v}, d=ell(v)-ell(x), for x<=v.
    if x == v:
        return 0
    p, s = parent[v], word[v][-1]
    h = right[x][s]
    if length[h] < length[x]:
        return subleading_R(h, p)
    return subleading_R(x, p) - 1 + int(le(h, p))

def show(v):
    return ''.join(map(str, word[v])) or 'e'

def certificate(x, z, w, up):
    def entry(v):
        return (show(v), length[w]-length[v], len(up[v]))
    return dict(x=entry(x), z=entry(z), w=show(w),
                x_in_z=embedding(x,z), z_in_w=embedding(z,w),
                star=[entry(v) for v in sorted(up[x])])

cnt, target_hist, isolated_q, all_det = Counter(), Counter(), Counter(), Counter()
samples = {}
for n, tops in enumerate(levels):
    for w in tops:
        cnt["tops"] += 1
        if n < 6:
            continue
        layers = [{w}]
        for _ in range(6):
            layers.append({d for y in layers[-1] for d in covers[y]})
        up = {y: [] for layer in layers for y in layer}
        for v in up:
            for d in down[v]:
                if d in up:
                    up[d].append(v)
        q, pos = {}, {}
        for k, layer in enumerate(layers):
            for y in sorted(layer):
                q[y] = len(up[y])-k
                assert q[y] >= 0 and (k > 2 or q[y] == 0)
                mask = 0
                for v in up[y]:
                    if length[v] == length[y]+1:
                        mask |= pos[v]
                if k == 4 and q[y] and not (mask & (1 << 3)):
                    # KL inversion at degree 3: [t]P = #coatoms + [t^3]R.
                    a = sum(le(y,c) for c in covers[w]) + subleading_R(y,w)
                    isolated_q[q[y], a] += 1
                    assert q[y] == 2*a
                pos[y] = mask | ((1 << k) if q[y] else 0)
                if k != 6:
                    continue
                x = y
                cnt["pairs"] += 1
                has4 = bool(mask & (1 << 4))
                has3 = bool(mask & (1 << 3))
                if has4 and not has3:
                    cnt["pos4_no3_all_starts"] += 1
                if q[x]:
                    continue
                cnt["zero"] += 1
                if not mask:
                    continue
                cnt["zero_needing_detection"] += 1
                detectors = [v for v in up[x] if q[v]]
                all_det[len(detectors)] += 1
                if has4:
                    cnt["zero_with_pos4"] += 1
                target = has4 and not has3
                if target:
                    cnt["target"] += 1
                    assert all(length[v] == length[x]+1 for v in detectors)
                    target_hist[len(detectors)] += 1
                if not detectors:
                    cnt["failures"] += 1
                labels = []
                if target:
                    labels.append("first_target")
                if not detectors:
                    labels.append("first_failure")
                if has4:
                    labels.append("first_zero_with_pos4")
                for label in labels:
                    if label not in samples:
                        candidates = layers[4] if has4 else up.keys()
                        z = min(v for v in candidates if q[v] and le(x,v))
                        samples[label] = certificate(x,z,w,up)
    if n in (20, 30, 40):
        print("through", n, dict(cnt),
              "target by number of positive covers", sorted(target_hist.items()),
              "all zero needing detection by detector count", sorted(all_det.items()),
              "isolated positive (corank-four q, KL linear coeff) by frequency",
              sorted(isolated_q.items()), flush=True)
for label, data in samples.items():
    print(label, "(entries: word, corank, upward count; embeddings 1-based)", data)
```
