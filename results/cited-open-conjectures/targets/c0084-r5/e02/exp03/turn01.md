```python
import numpy as np

A = ((2, -1, -1), (-2, 2, -2), (-1, -1, 2))
LIMIT, INF = 16, 99
identity = (1, 0, 0, 0, 1, 0, 0, 0, 1)

def right_product(g, s):
    return tuple(g[3*i+j] - g[3*i+s]*A[s][j]
                 for i in range(3) for j in range(3))

# BFS gives one reduced word per exact matrix and all right descents,
# including descents at the boundary (recorded from the shorter endpoint).
mat, index = [identity], {identity: 0}
right, parent, last = [[-1]*3], [-1], [-1]
word, length, support = [""], [0], [0]
start = [0]
for k in range(LIMIT):
    end = len(mat)
    start.append(end)
    for v in range(start[k], end):
        for s in range(3):
            if right[v][s] != -1:
                continue
            g = right_product(mat[v], s)
            u = index.get(g)
            if u is None:
                u = index[g] = len(mat)
                mat.append(g)
                right.append([-1]*3)
                parent.append(v)
                last.append(s)
                length.append(k+1)
                word.append(word[v]+str(s))
                support.append(support[v] | (1 << s))
            assert right[u][s] in (-1, v)
            right[v][s], right[u][s] = u, v

n = len(mat)
start.append(n)
desc = np.array([sum(1 << s for s, u in enumerate(row)
                     if u >= 0 and length[u] < length[v])
                 for v, row in enumerate(right)], dtype=np.uint8)
R = np.array(right, dtype=np.int32)
ell = np.array(length, dtype=np.int16)
# For v=p*s, the deletion products are p and the products u*s for
# all deletions u of p. R multiplies even when appending s cancels.
down = np.full((n, LIMIT), n, dtype=np.int32)
for v in range(1, n):
    k, p, s = length[v], parent[v], last[v]
    down[v, 0] = p
    down[v, 1:k] = R[down[p, :k-1], s]
    ds = down[v, :k]
    assert np.all(ds >= 0) and len(set(ds)) == k and np.all(ell[ds] < k)

print("Sphere sizes, lengths 0..16:", np.diff(start).tolist(), flush=True)
print("Columns: length, full-support tops, shared-descent pairs, "
      "h=0, h=1, 2<=h<inf, h=inf, tops with h=1, tops with 2<=h<inf",
      flush=True)
total = np.zeros(8, dtype=np.int64)
previous = {0: np.array([0], dtype=np.int32)}
first_far = first_one = None

for L in range(1, LIMIT+1):
    current = {}
    counts = np.zeros(8, dtype=np.int64)
    for w in range(start[L], start[L+1]):
        pref = previous[parent[w]]
        shifted = R[pref, last[w]]
        assert np.all(shifted >= 0)
        I = current[w] = np.union1d(pref, shifted)
        # Each deletion edge contributes one upward incidence at its
        # shorter endpoint. Padding goes into a separate sentinel bin.
        up = np.bincount(down[I].ravel(), minlength=n+1)
        degrees = ell[I] + up[I]
        assert degrees.min() >= L and degrees[-1] == L and I[-1] == w
        if support[w] != 7:
            assert np.all(degrees == L)
            continue

        h = np.full(n+1, INF, dtype=np.int16)
        h[I[degrees > L]] = 0
        cuts = np.searchsorted(I, start[:L+2])
        for k in range(L, 0, -1):
            vs = I[cuts[k]:cuts[k+1]]
            np.minimum.at(h, down[vs, :k], h[vs, None] + 1)

        shared = I[(desc[I] & desc[w]) != 0]
        hv = h[shared]
        one = shared[hv == 1]
        far = shared[(hv >= 2) & (hv < INF)]
        counts += (1, len(shared), np.count_nonzero(hv == 0), len(one),
                   len(far), np.count_nonzero(hv == INF),
                   int(len(one) > 0), int(len(far) > 0))

        def certificate(x):
            def upward(v):
                return I[np.any(down[I] == v, axis=1)]
            def wd(v):
                return (word[v] or "e", int(ell[v] + up[v]))
            steps = upward(x)
            assert len(steps) == L-length[x] and np.all(ell[steps] > ell[x])
            path = [x]
            while h[path[-1]] > 0:
                ys = upward(path[-1])
                path.append(int(ys[h[ys] == h[path[-1]]-1][0]))
            common = [s for s in range(3) if int(desc[x] & desc[w]) & (1 << s)]
            return dict(w=wd(w), x=wd(x), J=[common[0]], interval_size=len(I),
                        h=int(h[x]), shortest_path=list(map(wd, path)),
                        all_upward_neighbors=list(map(wd, steps)))

        if len(far) and first_far is None:
            first_far = certificate(int(far[0]))
            print("COUNTEREXAMPLE:", first_far, flush=True)
        if len(one) and first_one is None:
            first_one = certificate(int(one[0]))
    assert counts[1] == sum(counts[2:6])
    print(L, *map(int, counts), flush=True)
    total += counts
    previous = current

print("Totals:", *map(int, total))
print("First h=1 control:", first_one)
print("First shared-descent ordinary Lookup failure:", first_far)
```
