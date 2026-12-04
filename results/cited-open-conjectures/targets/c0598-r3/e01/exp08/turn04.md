```python
from itertools import combinations, permutations, product
from collections import Counter
import numpy as np

V = list(combinations(range(5), 2))
idx = {v: i for i, v in enumerate(V)}
N = [sum(1 << j for j, b in enumerate(V) if set(a).isdisjoint(b)) for a in V]
perms = [[idx[tuple(sorted((p[x], p[y])))] for x, y in V] for p in permutations(range(5))]

def bits(m):
    while m:
        u = m & -m
        yield u.bit_length() - 1
        m ^= u

def bag_paths(q):
    yield q
    if len(q) < 5:
        for i in bits(N[q[-1]]):
            if i not in q and all(not (N[i] >> j & 1) for j in q[:-1]):
                yield from bag_paths(q + (i,))

arms = [q for i in range(10) for q in bag_paths((i,)) if len(q) >= 2]

def feature(p, length, dirty):
    return 1 << (8 * (p == 4) + 2 * (length - 2) + dirty)

def signatures(a):
    # For single-crossing P7, the two arms have lengths adding to 7.
    # Joining color p must occur only at the tip of each arm; the other
    # nonzero color may appear inside at most one arm.
    actual = want = 0
    for q in arms:
        for p in (2, 4):
            if not (a[q[-1]] & p):
                continue
            if all(a[i] & ~p for i in q[:-1]):
                clean = all(a[i] & 1 for i in q[:-1])
                actual |= feature(p, len(q), not clean)
                want |= feature(p, 7-len(q), False)
                if clean:
                    want |= feature(p, 7-len(q), True)
    return actual, want

def layers():
    for a in product((1, 2, 4), repeat=10):
        if 2 in a and 4 in a:
            yield a
    for i in range(10):
        yield (1,)*i + (6,) + (1,)*(9-i)

def local(a):
    vs = [(i, p) for i, m in enumerate(a) for p in bits(m)]
    g = [sum(1 << j for j, (y, _) in enumerate(vs)
             if j != k and (i == y or N[i] >> y & 1))
         for k, (i, _) in enumerate(vs)]
    color = [0] + [sum(1 << j for j, (_, c) in enumerate(vs) if c == p) for p in (1, 2)]
    return [p for _, p in vs], g, color

def joined(A, B):
    ap, ag, ac = A
    bp, bg, bc = B
    n = len(ag)
    return ([v | (bc[p] << n) for p, v in zip(ap, ag)] +
            [(v << n) | ac[p] for p, v in zip(bp, bg)])

def haspath(g, k):
    def dfs(v, allowed, left):
        opts = g[v] & allowed
        if left == 1:
            return bool(opts)
        rest = allowed & ~g[v] & ~(1 << v)
        while opts:
            u = opts & -opts
            if dfs(u.bit_length()-1, rest, left-1):
                return True
            opts ^= u
        return False
    return any(dfs(i, ((1 << len(g))-1) ^ (1 << i), k-1) for i in range(len(g)))

def cop_horizon(g, t):
    n = len(g)
    full = np.uint32((1 << n) - 1)
    D = [v | (1 << i) for i, v in enumerate(g)]
    moves = [list(bits(m)) for m in D]
    ids = np.array([1 << i for i in range(n)], dtype=np.uint32)
    closed = np.array(D, dtype=np.uint32)
    occ = np.zeros((n,)*t, dtype=np.uint32)
    W = np.zeros_like(occ)
    for i in range(t):
        sh = (1,)*i + (n,) + (1,)*(t-i-1)
        occ |= ids.reshape(sh)
        W |= closed.reshape(sh)
    tabs = []
    for off in range(0, n, 8):
        tab = [0] * (1 << min(8, n-off))
        for m in range(1, len(tab)):
            u = m & -m
            tab[m] = tab[m ^ u] | D[off + u.bit_length()-1]
        tabs.append(np.array(tab, dtype=np.uint32))
    d = 1
    while not np.any(W == full):
        bad = full ^ W
        dil = np.zeros_like(W)
        for j, tab in enumerate(tabs):
            dil |= tab[(bad >> (8*j)) & 255]
        Z = occ | (full ^ dil)
        for i in range(t):
            A = np.moveaxis(Z, i, 0)
            B = np.empty_like(A)
            for x, M in enumerate(moves):
                B[x] = np.bitwise_or.reduce(A[M], axis=0)
            Z = np.moveaxis(B, 0, i)
        if np.array_equal(Z, W):
            return None
        W = Z
        d += 1
    return d

seen = set()
reps = []
for a in layers():
    if a not in seen:
        orbit = {tuple(a[i] for i in p) for p in perms}
        seen.update(orbit)
        reps.append((a, len(orbit), *signatures(a), local(a)))

screen, weights = Counter(), Counter()
survivors = []
for i, (a, na, actual, want, la) in enumerate(reps):
    for j in range(i+1):
        b, nb, actual_b, want_b, lb = reps[j]
        if want & actual_b:
            kind = "single-cross P7"
        elif haspath(joined(la, lb), 7):
            kind = "other P7"
        else:
            kind = "P7-free"
            survivors.append((i, j))
        screen[kind] += 1
        weights[kind] += (1 + (i != j)) * na * nb

assert sum(weights.values()) == 57012**2
print("all minimal pairs, orbits and ordered labelled counts:", dict(screen), dict(weights), flush=True)
orbit_stats, labelled_stats, examples = Counter(), Counter(), {}
for i, j in survivors:
    a, na, _, _, la = reps[i]
    b, nb, _, _, lb = reps[j]
    g = joined(la, lb)
    assert haspath(g, 6)
    for t in (1, 2, 3):
        d = cop_horizon(g, t)
        if d is not None:
            break
    else:
        raise AssertionError(("three cops failed", a, b))
    tag = (any(m & 1 for m in a+b), t, d)
    orbit_stats[tag] += 1
    labelled_stats[tag] += (1 + (i != j)) * na * nb
    examples.setdefault(tag, (a, b))
print("P7-free minimal pairs by (uses port zero, exact c, optimal cop turns):")
for key in sorted(orbit_stats):
    print(key, "orbits", orbit_stats[key], "ordered labelled", labelled_stats[key],
          "example", examples[key])
```
