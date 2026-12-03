```python
import numpy as np
import networkx as nx

L = (0, 1, 3)
TARGET = 1 << 24
C = {(x, y) for x in range(7) for y in L}
D0 = C | {(x, 2) for x in L}
lut = np.array([m.bit_count() for m in range(256)], dtype=np.uint8)
masks = np.arange(128)
multi = np.array([m.bit_count() >= 2 for m in range(128)])
lines = [sum(1 << ((x - a) % 7) for a in L) for x in range(7)]
fano = [m for m in range(128) if any(m & l == l for l in lines)]

def exact_weights(D, shifts):
    n = 1 << len(shifts)
    inter = np.empty(n, dtype=np.uint64)
    inter[0] = (1 << 63) - 1
    for k, (i, j) in enumerate(shifts):
        block = sum(1 << (((x+i) % 7) + 7*((y+j) % 9)) for x, y in D)
        s = 1 << k
        np.bitwise_and(inter[:s], np.uint64(block), out=inter[s:2*s])
    sizes = lut[inter.view(np.uint8).reshape(n, 8)].sum(axis=1, dtype=np.int32)
    sizes[0] = 0  # Mask zero cannot be selected; avoid representing 2^63.
    w = np.left_shift(np.int32(1), sizes)
    w[0] = 0
    for k in range(len(shifts)):
        s = 1 << k
        v = w.reshape(-1, 2*s)
        v[:, :s] -= v[:, s:]
    assert int(w[0]) == -int(w[1:].sum()) and w[1:].min() >= 0
    w[0] = 0
    for k in range(len(shifts)):
        s = 1 << k
        assert w.reshape(-1, 2*s)[:, s:].sum() == 1 << len(D)
    return w

def aggregate(w):
    # At axis i, replace a three-height mask by (rule, active bit).
    t = w.reshape((8,) * 7)
    for axis in range(7):
        v = np.moveaxis(t, axis, 0)
        z = np.empty_like(v)
        total = v.sum(axis=0, dtype=np.int32)
        for r in range(4):
            good = [m for m in range(8)
                    if (bool(m & (1 << r)) if r < 3 else m.bit_count() >= 2)]
            z[2*r+1] = v[good].sum(axis=0, dtype=np.int32)
            z[2*r] = total - z[2*r+1]
        t = np.moveaxis(z, 0, axis)
    axes = tuple(range(0, 14, 2)) + tuple(range(1, 14, 2))
    return t.reshape((4, 2)*7).transpose(axes).reshape(4**7, 128)

def rules(q):
    return tuple((0, 1, 3, "M")[(q >> (2*i)) & 3] for i in range(7))

def exact_multi_clique(row):
    nodes = [int(m) for m in masks[multi] if row[m]]
    g = nx.Graph()
    g.add_nodes_from((m, {"weight": int(row[m])}) for m in nodes)
    g.add_edges_from((m, n) for k, m in enumerate(nodes) for n in nodes[:k] if m & n)
    chosen, value = nx.algorithms.clique.max_weight_clique(g, weight="weight")
    assert all(m & n for m in chosen for n in chosen)
    assert sum(int(row[m]) for m in chosen) == value
    return chosen, value

control = exact_weights(D0, [(i, 0) for i in range(7)])
assert all(m & n for m in fano for n in fano)
assert control[fano].sum() == TARGET
print("unperturbed Fano control:", int(control[fano].sum()), flush=True)

shifts = [(i, j) for i in range(7) for j in L]
for b in range(7):
    D = (D0 - {(0, 0)}) | {(b, 4)}
    W = aggregate(exact_weights(D, shifts))
    stars = np.stack([W[:, (masks & (1 << i)) != 0].sum(axis=1)
                      for i in range(7)], axis=1)
    best = stars.max(axis=1)
    tail = W[:, multi].sum(axis=1)
    # A collection containing singleton {i} is bounded by the i-star.
    # Otherwise its entire weight is bounded by tail.
    todo = np.flatnonzero(tail > best)
    print("b", b, "largest singleton-free mass", int(tail.max()),
          "at", rules(int(tail.argmax())), "directly solved", len(W)-len(todo),
          "of", len(W), "uniform-height Fano weight", int(W[0, fano].sum()),
          flush=True)
    for q in todo:
        chosen, value = exact_multi_clique(W[q])
        best[q] = max(best[q], value)
        if value > TARGET:
            print("WITNESS", b, rules(int(q)),
                  sorted((m, int(W[q, m])) for m in chosen), value, flush=True)
            break
    if best.max() > TARGET:
        q = int(best.argmax())
        if stars[q].max() == best[q]:
            i = int(stars[q].argmax())
            print("STAR WITNESS", b, rules(q), i,
                  [(int(m), int(W[q, m])) for m in masks if m & (1 << i) and W[q, m]],
                  int(best[q]), flush=True)
        break
    print("b", b, "exact maximum", int(best.max()), "assignments attaining it",
          int((best == best.max()).sum()), "all-majority optimum", int(best[-1]),
          flush=True)
```
