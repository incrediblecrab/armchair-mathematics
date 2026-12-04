```python
from collections import Counter
import numpy as np

G = np.arange(1024, dtype=np.intp)
add = (G[:, None] ^ G) ^ (((G[:, None] & G) & 31) << 5)
neg = G ^ ((G & 31) << 5)

# H[l,g] means g is missing from the exact l-term packet sumset.
def extend(H, x):
    K = H.copy()
    K[1:] &= H[:-1, add[neg[x]]]
    return K

H0 = np.ones((21, 1024), dtype=bool)
H0[0, 0] = False
for x in (0, 1, 2, 4, 8, 16):
    for _ in range(3):
        H0 = extend(H0, x)

def next_values(H, used, candidates):
    # After adding x there are 10-used free extras. If any reachable
    # packet-plus-fixed-extras layer 20-j is full, any j of them finish.
    a = candidates[H[3, neg[candidates]] & H[19, neg[candidates]]]
    layers = range(10 + used, 20)
    layers = sorted(layers, key=lambda l: int(H[l].sum()) * int(H[l-1].sum()))
    for l in layers:
        if not len(a):
            break
        I, J = np.flatnonzero(H[l]), np.flatnonzero(H[l-1])
        if len(I) + len(J) > 1024:
            continue
        if not len(I) or not len(J):
            return a[:0]
        # An l-hole survives precisely when x is a difference I-J.
        if len(I)*len(J) <= len(a)*min(len(I), len(J)):
            ok = np.zeros(1024, bool)
            ok[add[I[:, None], neg[J]]] = True
            a = a[ok[a]]
        elif len(I) <= len(J):
            a = a[H[l-1, add[neg[a, None], I]].any(axis=1)]
        else:
            a = a[H[l, add[a[:, None], J]].any(axis=1)]
    return a

stats = Counter()
profiles = Counter()
examples = {}
for u in range(32):
    H1 = H0
    for _ in range(3):
        H1 = extend(H1, 3 + 32*u)
    for v in range(32):
        H = H1
        for _ in range(3):
            H = extend(H, 5 + 32*v)
        if not (H[4, 0] and H[20, 0]) or not H[9:20].any(axis=1).all():
            continue
        stats["unresolved packet lifts"] += 1
        A = next_values(H, 0, G)
        if not len(A):
            stats["excluded by first extra"] += 1
            continue
        # Indexed positions can have equal values. Keep loops explicitly;
        # permit up to THREE copies if the equal pair survives, so no
        # exclusion relies on assuming these are the only eight triples.
        graph = np.zeros((len(A), len(A)), bool)
        index = np.full(1024, -1, dtype=int)
        index[A] = np.arange(len(A))
        for i, x in enumerate(A):
            ys = next_values(extend(H, x), 1, A[i:])
            graph[i, index[ys]] = True
        graph |= graph.T.copy()
        capacity = np.where(graph.diagonal(), 3, 1)
        alive = np.ones(len(A), bool)
        while alive.any():
            available = graph[:, alive] @ capacity[alive] + (~graph.diagonal())
            new = alive & (available >= 11)
            if np.array_equal(new, alive):
                break
            alive = new
        n = int(alive.sum())
        profiles[(len(A), n)] += 1
        if not n:
            stats["excluded by compatible-pair capacity"] += 1
        else:
            stats["need higher constraints"] += 1
            if len(examples) < 6:
                examples[(u, v)] = (len(A), n, int(graph[np.ix_(alive, alive)].sum()),
                                     H[9:20].sum(axis=1).tolist(), A[alive][:12].tolist())
print("stage counts:", dict(stats))
print("(first-extra choices, values left after pair peeling):", sorted(profiles.items()))
print("residual examples (choices, core, directed edge/loop count, hole sizes, sample values):", examples)
```
