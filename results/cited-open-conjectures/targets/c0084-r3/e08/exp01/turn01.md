```python
import numpy as np
from itertools import combinations

def experiment(name, n, edges, order, longest):
    # Store x by the Dynkin labels of x^{-1} rho. Right multiplication
    # by s_i reflects these labels; a positive i-label means an ascent.
    adj = [[] for _ in range(n)]
    for a, b in edges:
        adj[a-1].append(b-1)
        adj[b-1].append(a-1)
    c, = [i for i in range(n) if len(adj[i]) == 3]
    A = sorted(adj[c])
    p = [1 << (5*i) for i in range(n)]
    delta = [sum(p[j] for j in adj[i]) - 2*p[i] for i in range(n)]
    def label(k, i):
        return ((k >> (5*i)) & 31) - 16

    layers = [np.array([17*sum(p)], dtype=np.int64)]
    for k in range(longest):
        a = layers[-1]
        nxt = []
        for i in range(n):
            v = label(a, i)
            up = v > 0
            nxt.append(a[up] + delta[i]*v[up])
        layers.append(np.unique(np.concatenate(nxt)))
    keys = np.concatenate(layers)
    assert len(keys) == order and len(layers[-1]) == 1
    bounds = np.r_[0, np.cumsum([len(a) for a in layers])]
    length = np.repeat(np.arange(longest+1, dtype=np.int8), np.diff(bounds))
    perm = np.argsort(keys).astype(np.int32)
    sorted_keys = keys[perm]
    assert np.all(sorted_keys[1:] > sorted_keys[:-1])
    R = np.empty((n, order), dtype=np.int32)
    descent = np.zeros(order, dtype=np.uint8)
    parent = np.zeros(order, dtype=np.int32)
    last = np.zeros(order, dtype=np.int8)
    for i in reversed(range(n)):
        v = label(keys, i)
        dest = keys + delta[i]*v
        ix = np.searchsorted(sorted_keys, dest)
        assert np.array_equal(sorted_keys[ix], dest)
        R[i] = perm[ix]
        down = v < 0
        assert np.array_equal(down, length[R[i]] < length)
        descent[down] |= 1 << i
        parent[down] = R[i, down]
        last[down] = i

    def word(x):
        ans = []
        while x:
            ans.append(int(last[x]))
            x = parent[x]
        return ans[::-1]

    def show(x):
        return ''.join(str(i+1) for i in word(x)) or 'e'

    def interval(top):
        inside = np.zeros(order, dtype=bool)
        inside[0] = True
        for i in word(top):
            inside |= inside[R[i]]
        assert inside[top] and not np.any(inside & (length > length[top]))
        return inside

    def product(x, path):
        for i in path:
            x = R[i, x]
        return int(x)

    # Given the IDs of g, tabulate x -> gx using x = parent(x) s_last(x).
    def left_actions(ids):
        out = np.empty((len(ids), order), dtype=np.int32)
        out[:, 0] = ids
        for k in range(1, longest+1):
            sl = slice(bounds[k], bounds[k+1])
            out[:, sl] = R[last[sl], out[:, parent[sl]]]
        return out

    ids = list(map(int, R[:, 0]))
    simple_left = left_actions(ids)
    seen = set(ids)
    for t in ids:
        for i in range(n):
            u = int(R[i, simple_left[i, t]])
            if u not in seen:
                ids.append(u)
                seen.add(u)
    assert len(ids) == longest
    del simple_left
    T = left_actions(ids)
    all_ids = np.arange(order, dtype=np.int32)
    ndown = np.zeros(order, dtype=np.int8)
    for row in T:
        assert np.array_equal(row[row], all_ids)
        ndown += length[row] < length
    assert np.array_equal(ndown, length)

    def degrees(mask):
        return mask[T].sum(axis=0, dtype=np.int16)

    w0 = order-1
    w = product(w0, A)
    old = interval(w)
    oldq = degrees(old) - int(length[w])
    assert length[w] == longest-3 and oldq[old].min() == 0
    print(name, "c =", c+1, "A =", [i+1 for i in A], "old interval =", int(old.sum()))
    print("B | interval zeros newly_zero flagged flagged_previously_positive "
          "unique_detector no_positive_cover no_defect1_cover failures", flush=True)
    best = None
    for bits in range(8):
        B = [i for j, i in enumerate(A) if bits & (1 << j)]
        top = product(w0, B + [c] + [i for i in A if i not in B])
        inside = interval(top)
        L = int(length[top])
        assert L == longest-4 and not np.any(inside & ~old)
        h = degrees(old & ~inside)
        q = oldq + 1 - h
        assert np.array_equal(q, degrees(inside) - L) and q[inside].min() == 0

        # Witnesses propagate through all Bruhat covers before any M_C filter.
        witness = np.where(inside & (q > 0), all_ids, -1).astype(np.int32)
        for k in reversed(range(L)):
            sl = slice(bounds[k], bounds[k+1])
            y = T[:, sl]
            via = np.where(length[y] == k+1, witness[y], -1).max(axis=0)
            witness[sl] = np.where(witness[sl] >= 0, witness[sl], via)
        assert not np.any((witness >= 0) & ~inside)

        zero = inside & (q == 0)
        x = np.flatnonzero(zero & (witness >= 0))
        C = descent[x] & descent[top]
        y = T[:, x]
        upward = inside[y] & (length[y] > length[x])
        eligible = upward & ((descent[y] & C) == C)
        positive = eligible & (q[y] > 0)
        cover = positive & (length[y] == length[x]+1)
        nd = positive.sum(axis=0)
        nc = cover.sum(axis=0)
        n1 = (cover & (q[y] == 1)).sum(axis=0)
        ne = eligible.sum(axis=0)
        raw = (upward & (q[y] > 0)).sum(axis=0)
        tag = ''.join(str(i+1) for i in B) or '-'
        print(tag, '|', int(inside.sum()), int(zero.sum()), int((zero & (oldq > 0)).sum()),
              len(x), int((oldq[x] > 0).sum()), int((nd == 1).sum()),
              int((nc == 0).sum()), int((n1 == 0).sum()), int((nd == 0).sum()), flush=True)

        if len(x):
            j = np.lexsort((x, -raw, ne, nd, n1 != 0, nc != 0, nd != 0))[0]
            key = tuple(map(int, (nd[j] != 0, nc[j] != 0, n1[j] != 0,
                                  nd[j], ne[j], -raw[j], length[x[j]])))
            if best is None or key < best[0]:
                u, cm = int(x[j]), int(C[j])
                z = int(witness[u])
                assert interval(z)[u] and inside[z]
                def recount(v):
                    return sum(bool(inside[row[v]]) for row in T)
                assert recount(u) == L and recount(z) > L
                neighbors = []
                for t, row in zip(ids, T):
                    v = int(row[u])
                    if inside[v] and length[v] > length[u] and all(
                        length[R[i, v]] < length[v] for i in range(n) if cm & (1 << i)
                    ):
                        neighbors.append((show(t), show(v), int(length[v]), recount(v)))
                assert len(neighbors) == ne[j] and sum(d > L for _, _, _, d in neighbors) == nd[j]
                best = (key, dict(B=tag, top=show(top), L=L, x=show(u), lx=int(length[u]),
                                  C=[i+1 for i in range(n) if cm & (1 << i)],
                                  dx=recount(u), old_qx=int(oldq[u]), hx=int(h[u]),
                                  witness=show(z), lz=int(length[z]), dz=recount(z),
                                  unfiltered_positive=int(raw[j]),
                                  eligible_t_y_length_degree=neighbors))
    print("Most constrained example:", None if best is None else best[1], flush=True)

def D(n):
    return [(i, i+1) for i in range(1, n-2)] + [(n-2, n-1), (n-2, n)]

experiment("D6", 6, D(6), 23040, 30)
experiment("E6", 6, [(1,2),(2,3),(3,4),(4,5),(3,6)], 51840, 36)
experiment("D7", 7, D(7), 322560, 42)
```
