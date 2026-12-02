```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
import random
import numpy as np

N = 22
FULL = (1 << N) - 1
pairs = list(combinations(range(N), 2))
shapes = [
    (1, 9), (3, 7), (5, 5),
    (1, 1, 7), (1, 3, 5), (3, 3, 3),
    (1, 1, 1, 5), (1, 1, 3, 3),
    (1, 1, 1, 1, 3), (1, 1, 1, 1, 1, 1),
]
roles = []
for shape in shapes:
    placements = set()
    for i in range(len(shape)):
        for j in range(len(shape)):
            if i != j:
                rest = tuple(sorted((s for h, s in enumerate(shape)
                                     if h not in (i, j)), reverse=True))
                placements.add((shape[i] - 1, shape[j] - 1, rest))
    roles.extend((shape, a, b, rest) for a, b, rest in sorted(placements))

def bits(m):
    while m:
        z = m & -m
        yield z
        m ^= z

@lru_cache(maxsize=16384)
def subsets(m, k):
    return tuple(map(sum, combinations(bits(m), k)))

def take(m, k):
    out = 0
    for _ in range(k):
        z = m & -m
        assert z
        out |= z
        m ^= z
    return out

def barrier(H, u, v):
    # The new edge joins distinct parts. A and B are pools for extra
    # vertices in u's and v's parts; every other part must lie in A & B.
    def restrict(pool, chosen):
        for z in bits(chosen):
            pool &= H[z.bit_length() - 1]
        return pool

    def place(A, B, a, b, rest, used):
        r = sum(rest)
        if A.bit_count() < a + r or B.bit_count() < b + r:
            return None
        if rest:
            common = A & B
            if common.bit_count() < r:
                return None
            for part in subsets(common, rest[0]):
                allowed = restrict(A | B, part)
                found = place(A & allowed, B & allowed, a, b, rest[1:], used | part)
                if found is not None:
                    return found
        else:
            for part in subsets(A, a):
                other = restrict(B, part)
                if other.bit_count() >= b:
                    return used | part | take(other, b)
        return None

    endpoints = (1 << u) | (1 << v)
    for shape, a, b, rest in roles:
        core = place(H[v], H[u], a, b, rest, endpoints)
        if core is not None:
            assert core.bit_count() == sum(shape)
            return shape, core
    return None

def add(H, u, v):
    H[u] |= 1 << v
    H[v] |= 1 << u

base = [0] * N
for u, v in pairs:
    clique = v < 6 and (u, v) != (0, 1)
    triples = (6 <= u < v < 15 and (u-6)//3 != (v-6)//3 and (u, v) != (6, 9))
    if clique or triples:
        assert barrier(base, u, v) is None
        add(base, u, v)
assert barrier(base, 0, 1)[0] == (1,)*6
assert barrier(base, 6, 9)[0] == (3, 3, 3)
initial_missing = [(u, v) for u, v in pairs if not (base[u] >> v) & 1]

runs = []
for seed in range(32):
    H = base.copy()
    order = initial_missing.copy()
    random.Random(seed).shuffle(order)
    for u, v in order:
        if max(H[u].bit_count(), H[v].bit_count()) < 7 and barrier(H, u, v) is None:
            add(H, u, v)
    obs = {(u, v): barrier(H, u, v) for u, v in pairs if not (H[u] >> v) & 1}
    free = [e for e, w in obs.items() if w is None]
    assert all(max(H[u].bit_count(), H[v].bit_count()) == 7 for u, v in free)
    runs.append((len(free), seed, H, obs))

print("seed, H-edge count, uncapped addable count:")
print([(s, len(pairs)-len(obs), f) for f, s, H, obs in runs])
print("uncapped addable histogram:", sorted(Counter(r[0] for r in runs).items()))

# Independent definition-level check on the closest run and every saturated run.
# p[M] pairs the largest vertex x with each possible smaller neighbor y.
pop = np.zeros(1 << N, dtype=np.uint8)
for x in range(N):
    b = 1 << x
    pop[b:2*b] = pop[:b] + 1
ten = np.flatnonzero(pop == 10).astype(np.int32)
assert len(ten) == 646646
best = min((f, s) for f, s, _, _ in runs)
for f, seed, H, obs in runs:
    if f and (f, seed) != best:
        continue
    p = np.zeros(1 << N, dtype=np.int64)
    p[0] = 1
    for x in range(N):
        b = 1 << x
        for y in range(x):
            c = 1 << y
            if not H[x] & c:
                dst = p[b:2*b].reshape(-1, 2*c)
                src = p[:b].reshape(-1, 2*c)
                dst[:, c:] += src[:, :c]
    residual = p[ten]
    assert residual.min() > 0
    print("checked seed, H adjacency bitmasks:", seed, H)
    print("min/max p(10-set), number attaining min:", int(residual.min()),
          int(residual.max()), int(np.count_nonzero(residual == residual.min())))

    def exterior_matching(m):
        edges = []
        while m:
            xbit = m & -m
            x = xbit.bit_length() - 1
            rest = m ^ xbit
            ybit = next(y for y in bits(rest & ~H[x]) if p[rest ^ y] > 0)
            edges.append((x, ybit.bit_length()-1))
            m = rest ^ ybit
        return edges

    first_free = True
    for (u, v), w in obs.items():
        e = (1 << u) | (1 << v)
        through = (ten & e) == e
        S = ten[through]
        surviving = residual[through] - p[S ^ e]
        least = int(surviving.min())
        assert (least == 0) == (w is not None)
        if w is None and first_free:
            print("dispensable G-edge, min p after deletion over ALL 10-sets:",
                  (u, v), min(least, int(residual[~through].min())))
            first_free = False
        if not f:
            shape, core = w
            s = core | take(FULL ^ core, 10 - core.bit_count())
            assert p[s] == p[s ^ e] > 0
            M = exterior_matching(FULL ^ s)
            assert len(M) == 6
            print("critical G-edge, residual mask, p before, p after, exterior matching:",
                  (u, v), s, int(p[s]), 0, M)
    print("directly confirmed critical / dispensable:", len(obs)-f, f)
```
