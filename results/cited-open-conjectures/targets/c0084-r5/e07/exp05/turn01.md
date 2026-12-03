```python
import numpy as np
from collections import Counter
from itertools import product

A = np.array([1, 1, 1, -1, -1, -1])
E = np.arange(1, 7)
J = (0, 1, 3, 4)  # zero-based adjacent-position indices
params = list(product(range(4), repeat=2))
bases = np.array([[3, 2, 1-6*r, 6+6*r, 5, 4] + 6*k*A for k, r in params])

def lengths(V):
    return sum(abs((V[:, j] - V[:, i]) // 6)
               for j in range(6) for i in range(j))

def reduction(w):
    v = w.copy()
    steps = []
    while not np.array_equal(v, E):
        for i in range(6):
            j = (i+1) % 6
            shift = 6 if j == 0 else 0
            d = v[i] - v[j] - shift
            if d > 0:
                v[i] -= d
                v[j] += d
                steps.append((i, j, shift))
                break
        else:
            raise AssertionError(v)
    assert len(steps) == lengths(w[None, :])[0]
    return steps

def below(V, w, steps):
    # The p=6 rank inequalities imply max(v) <= max(w).
    ids = np.flatnonzero(V.max(axis=1) <= w.max())
    ok = np.zeros(len(V), dtype=bool)
    if len(ids):
        c = np.ascontiguousarray(V[ids].T)
        # Greedy subword test against a reduced expression, from its right end.
        for i, j, shift in steps:
            d = np.maximum(0, c[i] - c[j] - shift)
            c[i] -= d
            c[j] += d
        ok[ids] = (c == E[:, None]).all(axis=0)
    return ok

stats, survivors, target, by_kr, losses = (Counter() for _ in range(5))
best = {}
for h, m in product(range(-3, 4), range(3, 7)):
    w = np.array([3+6*m, 8, 7, 11, -12, 4-6*m]) + 6*h*A
    assert w.sum() == 21 and len(set(w % 6)) == 6
    assert all(w[i] > w[i+1] for i in J)
    steps = reduction(w)
    L = len(steps)
    labels = [(a, a+d) for a in range(1, 7) for d in range(1, 2*L+1) if d % 6]
    special = labels.index((2, 5))
    delta = np.zeros((len(labels), 6), dtype=int)
    for n, (a, b) in enumerate(labels):
        delta[n, (a-1) % 6] = b-a
        delta[n, (b-1) % 6] = a-b

    def products(v):
        return v + delta[:, (v-1) % 6]

    assert below(products(w), w, steps).sum() == L
    stats["tops"] += 1
    for ix in np.flatnonzero(below(bases, w, steps)):
        k, r = params[ix]
        x = bases[ix]
        assert all(x[i] > x[i+1] for i in J)
        P = products(x)
        assert [i+1 for i in J if P[special, i] < P[special, i+1]] == [1, 5]
        ok = below(P, w, steps)
        lx = int(lengths(x[None, :])[0])
        le = lengths(P)
        assert le[special] > lx and np.sum(ok & (le < lx)) == lx
        stats["comparable"] += 1
        dx = int(ok.sum())
        assert dx >= L
        if dx != L:
            stats["positive_base"] += 1
            continue
        stats["zero_base"] += 1
        up = np.flatnonzero(ok & (le > lx))
        assert len(up) == L-lx
        degrees = []
        for batch in range(0, len(up), 12):
            V = np.concatenate([products(P[n]) for n in up[batch:batch+12]])
            degrees.extend(below(V, w, steps).reshape(-1, len(labels)).sum(axis=1).tolist())
        assert all(d >= L for d in degrees)
        edges = [(labels[n], d, tuple(i+1 for i in J if P[n, i] < P[n, i+1]))
                 for n, d in zip(up, degrees)]
        sd = next((d-L for t, d, mask in edges if t == (2, 5)), None)
        target[sd] += 1
        pos = [edge for edge in edges if edge[1] > L]
        if not pos:
            stats["no_positive_up"] += 1
            continue
        stats["decisive"] += 1
        eligible = [(t, d) for t, d, mask in edges if not mask]
        npos = sum(d > L for t, d in eligible)
        survivors[npos] += 1
        by_kr[k, r] += 1
        losses.update(mask for t, d, mask in pos)
        if not npos:
            stats["counterexamples"] += 1
        example = dict(k=k, r=r, h=h, m=m, x=x.tolist(), w=w.tolist(), lx=lx,
                       L=L, dx=dx, target_defect=sd, eligible=eligible, positive=pos)
        key = (npos, len(eligible), -len(pos), L)
        for group in (["any", "target_positive"] if sd is not None and sd > 0 else ["any"]):
            if group not in best or key < best[group][0]:
                best[group] = (key, example)

print("counts:", dict(stats))
print("t_2,5 defect at zero bases (None = outside):", dict(target))
print("decisive pairs by number of positive eligible neighbors:", dict(survivors))
print("decisive pairs by (k,r):", dict(by_kr))
print("positive neighbor occurrences by lost descents:", dict(losses))
for group, (_, example) in best.items():
    print(group, example)
```
