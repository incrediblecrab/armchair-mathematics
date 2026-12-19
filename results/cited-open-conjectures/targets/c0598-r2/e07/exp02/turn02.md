```python
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
import numpy as np

aligned = list(map(int, """2122 2123 2271 2495 2551 2559 2634 2635 3006
3007 3062 3063 3067 3070 3071 3455 3510 3511 3515 3518 3519 3567 3571
3574 3575 3579 3582 3583 3807 3831 3838 3839 3946 3951 3959 3967 3999
4015 4022 4023 4026 4027 4030 4031 4062 4063 4079 4082 4083 4086 4087
4090 4091 4094 4095""".split()))
twisted = list(map(int, """3067 3070 3071 3510 3511 3518 3519 3574 3575
3579 3582 3583 3831 3839 3967 3999 4022 4023 4030 4031 4063 4079 4086
4087 4091 4094 4095""".split()))
assert (len(set(aligned)), len(set(twisted))) == (55, 27)

n = 30
full = (1 << n) - 1
pair = [frozenset(((i-s) % 5, (i+s) % 5)) for s in (1, 2) for i in range(5)]
flip = [pair.index(frozenset({0:1, 1:0}.get(x, x) for x in p)) for p in pair]

def graph(m, twist):
    A = [0]*n
    for u, v in combinations(range(n), 2):
        j, a = divmod(u, 10)
        h, b = divmod(v, 10)
        if j == h:
            edge = pair[a].isdisjoint(pair[b])
        else:
            if (j+1) % 3 != h:
                j, h, a, b = h, j, b, a
            if twist and j == 2:
                b = flip[b]
            d = (a % 5 - b % 5) % 5
            edge = (m >> (6*(a//5) + 3*(b//5) + min(d, 5-d))) & 1
        if edge:
            A[u] |= 1 << v
            A[v] |= 1 << u
    return A

def vertices(m):
    return [v for v in range(n) if (m >> v) & 1]

def count_p6(A):
    # A P6 splits uniquely at its middle edge into two induced P3s.
    # Their only cross-edge must join an endpoint of each.
    triples = [(a,b,c) for b in range(n)
               for a,c in combinations(vertices(A[b]), 2) if not (A[a] >> c) & 1]
    masks = [(1<<a) | (1<<b) | (1<<c) for a,b,c in triples]
    Q = np.array(masks, dtype=np.uint32)
    centers = np.array([1<<b for a,b,c in triples], dtype=np.uint32)
    total = 0
    for (a,b,c), q in zip(triples, masks):
        touched = Q & (A[a] | A[b] | A[c])
        single = (touched & (touched - np.uint32(1))) == 0
        endpoint_only = (A[a] ^ A[c]) & ~A[b]
        total += np.count_nonzero((Q > q) & ((Q & q) == 0) & single
                                  & ((touched & endpoint_only) != 0)
                                  & ((touched & centers) == 0))
    return int(total)

def capture_turn(A, k):
    # W[C,r]: capture within the current turn bound, with cops to move.
    N = [vertices(a | (1<<v)) for v,a in enumerate(A)]
    near = np.array([[(r in L) for r in range(n)] for L in N])
    immediate = near if k == 1 else (near[:,None,:] | near[None,:,:])
    W = immediate.copy()
    turns = 1
    while not W.all(axis=-1).any():
        # At C' the robber must have no reply escaping the previous bound.
        X = np.stack([W[..., L].all(axis=-1) for L in N], axis=-1)
        for axis in range(k):
            Y = np.moveaxis(X, axis, 0)
            X = np.moveaxis(np.stack([Y[L].any(axis=0) for L in N]), 0, axis)
        X |= immediate
        assert np.all(~W | X)
        if np.array_equal(W, X):
            return None
        W = X
        turns += 1
    return turns

for twist, masks in enumerate((aligned, twisted)):
    counts = Counter()
    sharp = []
    for m in masks:
        A = graph(m, twist)
        assert count_p6(A) == 0, (m, twist)
        for k in (1, 2):
            t = capture_turn(A, k)
            if t is not None:
                counts[k,t] += 1
                break
        else:
            sharp.append(m)
            counts[3, (2 if m in (2122,2123,2634) else 1)] += 1
    print(("aligned", "twisted")[twist], "independently P6-free:", len(masks),
          "(exact cop number, optimal capture turns):", sorted(counts.items()),
          "masks needing three cops:", sharp, flush=True)

exceptional = (2122, 2123, 2634)
def common_strategy(masks):
    graphs = [graph(m, False) for m in masks]
    Ns = [[a | (1<<u) for u,a in enumerate(A)] for A in graphs]
    placements = []
    for C in combinations_with_replacement(range(n), 3):
        a,b,c = C
        holes = [full ^ (N[a] | N[b] | N[c]) for N in Ns]
        union = 0
        for H in holes:
            union |= H
        placements.append((union.bit_count(), sum(H.bit_count() for H in holes),
                           C, union, holes))
    for _, _, C, union, holes in sorted(placements):
        replies = []
        for r in vertices(union):
            active = [j for j,H in enumerate(holes) if H & (1<<r)]
            moves = []
            for u in C:
                allowed = full
                for j in active:
                    allowed &= Ns[j][u]
                moves.append(sorted(vertices(allowed), key=lambda v: (v != u, v)))
            for D in product(*moves):
                a,b,c = D
                if all(Ns[j][r] & ~(Ns[j][a] | Ns[j][b] | Ns[j][c]) == 0
                       for j in active):
                    replies.append((r, tuple(masks[j] for j in active), D))
                    break
            else:
                break
        else:
            return C, [vertices(H) for H in holes], replies
    return None

cert = common_strategy(exceptional)
if cert is not None:
    print("Common two-turn certificate: (opening, safe starts per mask, "
          "(robber, applicable masks, cop destinations) rows):", cert)
else:
    for m in exceptional:
        print("Two-turn certificate:", m, common_strategy((m,)))
```
