```python
from itertools import permutations, product, combinations_with_replacement
from collections import Counter
from functools import lru_cache
import networkx as nx
import numpy as np

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def graph(B, complement):
    # Local vertex 0 is the center; local vertices 1,...,6 are leaves.
    spread = sum(1 << (7*c) for c in range(6))
    A = []
    for c in range(6):
        shift = 7*c
        A.append(126 << shift)
        for i, row in enumerate(B):
            inside = (63 & ~row & ~(1 << i)) if complement else 0
            A.append(((1 | (inside << 1)) << shift) |
                     ((row << 1) * (spread ^ (1 << shift))))
    return A

def path8(A):
    # Twins in the same cell cannot both belong to an induced P8.
    keep = [0]
    for v in range(1, 7):
        if not any((A[u] ^ A[v]) & ~((1 << u) | (1 << v)) == 0
                   for u in keep):
            keep.append(v)
    live = sum(1 << (7*c + v) for c in range(6) for v in keep)
    prefix = [(1 << (7*min(6, h+1))) - 1 for h in range(7)]
    path = []
    def extend(v, free, h, left):
        opts = A[v] & free & prefix[h]
        if not opts:
            return False
        if left == 1:
            path.append((opts & -opts).bit_length() - 1)
            return True
        later = free & ~A[v] & ~(1 << v)
        if later.bit_count() < left-1:
            return False
        for w in bits(opts):
            path.append(w)
            if extend(w, later, max(h, w//7+1), left-1):
                return True
            path.pop()
        return False
    for v in keep:
        path[:] = [v]
        if extend(v, live ^ (1 << v), 1, 7):
            assert all(bool(A[u] & (1 << w)) == (s == t+1)
                       for t, u in enumerate(path)
                       for s, w in enumerate(path) if t < s)
            return tuple(path)
    return None

@lru_cache(None)
def quotient(j):
    # Store only unordered cop multisets up to cell permutations. To transport
    # a robber mask back, remember where the SAME permutation sent each cell.
    k, n = j-1, 7*j
    reps, ids, multisets, origins, shifts = [], {}, {}, [], []
    for C in combinations_with_replacement(range(n), k):
        groups = [tuple(v % 7 for v in C if v//7 == c) for c in range(j)]
        order = sorted(range(j), key=groups.__getitem__, reverse=True)
        rep = tuple(7*t+i for t,c in enumerate(order) for i in groups[c])
        if rep not in ids:
            ids[rep] = len(reps)
            reps.append(rep)
        multisets[C] = len(origins)
        origins.append(ids[rep])
        shifts.append([7*order.index(c) for c in range(j)])
    lookup = np.array([multisets[tuple(sorted(C))]
                       for C in product(range(n), repeat=k)]).reshape((n,)*k)
    return (np.array(reps), np.array(origins),
            np.array(shifts, dtype=np.uint32).T, lookup)

def resists(A, j):
    reps, origins, shifts, lookup = quotient(j)
    n = 7*j
    full = (1 << n)-1
    N = [(A[v] & full) | (1 << v) for v in range(n)]
    moves = [list(bits(m)) for m in N]
    S = np.uint32(full) ^ np.bitwise_or.reduce(
        np.array(N, dtype=np.uint32)[reps], axis=1)
    dil = np.zeros((j,128), dtype=np.uint32)
    for c in range(j):
        for m in range(1,128):
            b = m & -m
            dil[c,m] = dil[c,m^b] | np.uint32(N[7*c+b.bit_length()-1])
    rounds = 0
    while np.all(S):
        # For destination D, E[D] comprises r with N[r] intersecting S[D].
        E = np.zeros_like(S)
        for c in range(j):
            E |= dil[c,(S >> (7*c)) & 127]
        base = E[origins]
        transported = np.zeros_like(base)
        for c in range(j):
            transported |= ((base >> shifts[c]) & 127) << (7*c)
        X = transported[lookup]
        # Universal quantifier over simultaneous cop moves, one axis at a time.
        for axis in range(j-1):
            Y = np.moveaxis(X, axis, 0)
            Z = np.empty_like(Y)
            for v, mv in enumerate(moves):
                Z[v] = np.bitwise_and.reduce(Y[mv], axis=0)
            X = np.moveaxis(Z, 0, axis)
        new = S & X[tuple(reps.T)]
        rounds += 1
        if np.array_equal(S, new):
            return True, rounds, min(int(m).bit_count() for m in S)
        S = new
    return False, rounds, 0

stats = [Counter(), Counter()]
examples = {}
perms = list(permutations(range(6)))
atlas = [H for H in nx.graph_atlas_g() if len(H) == 6]
assert len(atlas) == 156

for index, H in enumerate(atlas):
    off = [sum(1 << v for v in H[u]) for u in range(6)]
    aut = [p for p in perms if all(off[p[u]] >> p[v] & 1 for u,v in H.edges)]
    diags = {}
    seen = set()
    for d in range(64):
        if d not in seen:
            orbit = {sum(1 << p[i] for i in bits(d)) for p in aut}
            seen.update(orbit)
            diags[d] = len(orbit)
    assert sum(diags.values()) == 64
    for rule in (0,1):
        s = stats[rule]
        witnesses = []
        for d, weight in diags.items():
            B = [row | (((d >> i) & 1) << i) for i,row in enumerate(off)]
            s["templates"] += weight
            if not any(B):
                s["disconnected"] += weight
                continue
            # A path only constrains a diagonal bit if it uses that leaf
            # label in two different cells. Reuse its exact witness if possible.
            if any(d & mask == value for mask,value in witnesses):
                s["contains_P8"] += weight
                continue
            A = graph(B, rule)
            p = path8(A)
            if p is not None:
                mask = 0
                for t,u in enumerate(p):
                    for v in p[t+1:]:
                        if u//7 != v//7 and u%7 == v%7 and u%7:
                            mask |= 1 << (u%7-1)
                witnesses.append((mask,d & mask))
                s["contains_P8"] += weight
                continue
            s["connected_P8_free"] += weight
            for j in (2,3,4):
                survives, rounds, minimum = resists(A, j)
                if not survives:
                    s[f"first_loss_j{j}"] += weight
                    break
                s[f"pass_j{j}"] += weight
                examples.setdefault((rule,j), (B,rounds,minimum))
            else:
                raise AssertionError(("unexpected four-cell survivor",B,rule))
    if (index+1) % 39 == 0:
        print("off-diagonal graphs:",index+1,[dict(s) for s in stats],flush=True)

for rule,s in enumerate(stats):
    assert s["templates"] == 9984
    assert s["templates"] == s["disconnected"] + s["contains_P8"] + s["connected_P8_free"]
    assert s["connected_P8_free"] == sum(s[f"first_loss_j{j}"] for j in (2,3,4))
    print("FINAL", ("no within-leaf edges","within-leaf complement")[rule],dict(s))
print("First surviving matrices (row bit 0 = label 1), iterations, minimum fixed-point row size:",examples)
```
