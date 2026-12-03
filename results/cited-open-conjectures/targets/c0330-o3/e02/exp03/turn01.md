```python
from itertools import combinations, permutations
from collections import Counter
import numpy as np

def vertices(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def path(A, mask, length):
    if mask.bit_count() < length:
        return None

    def extend(v, unused, need):
        if not need:
            return (v,)
        for w in vertices(A[v] & unused):
            tail = extend(w, unused ^ (1 << w), need - 1)
            if tail is not None:
                return (v,) + tail
        return None

    for v in vertices(mask):
        p = extend(v, mask ^ (1 << v), length - 1)
        if p is not None:
            return p
    return None

def witness(A, s):
    full = (1 << len(A)) - 1
    eligible = sum(1 << v for v, a in enumerate(A) if a.bit_count() >= s + 6)
    paths = {}

    def visit(Q, candidates, common, left):
        if not left:
            if common not in paths:
                paths[common] = path(A, common, 7)
            if paths[common] is not None:
                return Q, paths[common]
            return None
        while candidates.bit_count() >= left:
            b = candidates & -candidates
            candidates ^= b
            v = b.bit_length() - 1
            new = common & A[v]
            if new.bit_count() >= 7 + left - 1:
                out = visit(Q + (v,), candidates & new, new, left - 1)
                if out is not None:
                    return out
        return None

    return visit((), eligible, full, s)

def add(A, u, v):
    A[u] |= 1 << v
    A[v] |= 1 << u

def certify_original(A, s):
    hist, longest = Counter(), {}
    for Q in combinations(range(len(A)), s):
        common = (1 << len(A)) - 1
        for v in Q:
            if not (common >> v) & 1:
                break
            common &= A[v]
        else:
            if common not in longest:
                longest[common] = next(
                    (t for t in range(7, 0, -1) if path(A, common, t) is not None), 0)
            hist[longest[common]] += 1
    assert hist[7] == 0
    return dict(sorted(hist.items()))

def check_witness(A, u, v, s, w):
    Q, P = w
    assert len(Q) == s and len(P) == 7 and len(set(Q + P)) == s + 7
    edges = list(combinations(Q, 2)) + [(x, y) for x in Q for y in P] + list(zip(P, P[1:]))
    missing = {tuple(sorted((x, y))) for x, y in edges if not (A[x] >> y) & 1}
    assert missing == {tuple(sorted((u, v)))}

def scan(h):
    n = 3 * h
    keys = ([(r, r, d) for r in range(3) for d in (1, 2, 3)] +
            [(r, t, d) for r, t in combinations(range(3), 2) for d in range(4)])
    index = {k: i for i, k in enumerate(keys)}
    orbits = [[] for _ in keys]
    sentinel = 1 << 21
    edgebit = np.full((n, n), sentinel, dtype=np.uint32)
    for u, v in combinations(range(n), 2):
        r, i = divmod(u, h)
        t, j = divmod(v, h)
        d = min((i-j) % h, (j-i) % h)
        a = index[r, t, d]
        orbits[a].append((u, v))
        edgebit[u, v] = edgebit[v, u] = 1 << a
    assert all(orbits) and sum(map(len, orbits)) == n*(n-1)//2

    cost = np.zeros(sentinel, dtype=np.uint16)
    for a, orbit in enumerate(orbits):
        b = 1 << a
        cost[b:2*b] = cost[:b] + len(orbit)

    relabel = []
    for perm in permutations(range(3)):
        for unit in ((1,) if h == 6 else (1, 2, 3)):
            trans = []
            for r, t, d in keys:
                x, y = sorted((perm[r], perm[t]))
                z = min((unit*d) % h, (-unit*d) % h)
                trans.append(1 << index[x, y, z])
            relabel.append(trans)

    for s in ((4,) if h == 6 else (4, 5, 6, 7)):
        m = n-s
        rhs = s*(s-1)//2 + s*m + m - m//14
        ok = cost < rhs
        cap = int(cost[ok].max())
        cheap = int(ok.sum())

        # Internal edges of each possible Q, and all edges from each v to Q.
        # The diagonal sentinel rejects Q containing a marked endpoint.
        Q = np.array(list(combinations(range(n), s)), dtype=np.intp)
        inner = np.zeros(len(Q), dtype=np.uint32)
        for i, j in combinations(range(s), 2):
            inner |= edgebit[Q[:, i], Q[:, j]]
        spokes = np.array([np.bitwise_or.reduce(edgebit[v, Q], axis=1) for v in range(n)])
        for a, orbit in enumerate(orbits):
            u, v = orbit[0]
            req = inner | spokes[u] | spokes[v]
            b = 1 << a
            req = req[(req & (sentinel | b)) == 0]
            # Upward closure: which masks contain every required edge of some Q?
            tab = np.zeros(sentinel, dtype=np.bool_)
            tab[req] = True
            for j in range(21):
                if j != a:
                    z = tab.reshape(-1, 2, 1 << j)
                    z[:, 1, :] |= z[:, 0, :]
            tab.reshape(-1, 2, b)[:, 1, :] = True  # no repair needed for a present orbit
            ok &= tab

        pool = set(map(int, np.flatnonzero(ok)))
        passed = len(pool)
        print("FILTER h,s,rhs,effective_cap,cheap,common:", h,s,rhs,cap,cheap,passed,flush=True)
        accounted = free = saturated = reps = 0
        while pool:
            mask = pool.pop()
            chosen = tuple(vertices(mask))
            equiv = {sum(tr[i] for i in chosen) for tr in relabel}
            assert equiv - {mask} <= pool
            pool.difference_update(equiv)
            weight = len(equiv)
            accounted += weight
            reps += 1
            A = [0]*n
            for i in chosen:
                for u,v in orbits[i]:
                    add(A,u,v)
            assert sum(a.bit_count() for a in A) == 2*int(cost[mask])
            if witness(A,s) is not None:
                continue
            free += weight
            repairs = []
            for i, orbit in enumerate(orbits):
                if mask >> i & 1:
                    continue
                u,v = orbit[0]
                B = A.copy()
                add(B,u,v)  # one edge, not its whole orbit
                w = witness(B,s)
                if w is None:
                    break
                check_witness(A,u,v,s,w)
                repairs.append(((u,v),w))
            else:
                if saturated == 0:
                    print("HIT vertices=r*h+i; h,s,edges,chosen_keys:",h,s,int(cost[mask]),
                          [keys[i] for i in chosen],flush=True)
                    print("ORIGINAL s-cliques by longest common-neighborhood path order:",
                          certify_original(A,s),flush=True)
                    print("REPAIRS (added pair,(center,ordered path)):",repairs,flush=True)
                saturated += weight
        assert accounted == passed
        print("RESULT h,s,all_masks,cheap,common,common_reps,common_and_free,saturated:",
              h,s,sentinel,cheap,passed,reps,free,saturated,flush=True)

# Oracle control: K_s joined to two disjoint 6-cliques. Every missing pair
# bridges those cliques; the unmodified graph has no target.
for s in (4,5,6,7):
    A = [0]*(s+12)
    for u,v in combinations(range(s+12),2):
        if u < s or (u-s)//6 == (v-s)//6:
            add(A,u,v)
    assert witness(A,s) is None
    B = A.copy()
    add(B,s,s+6)
    check_witness(A,s,s+6,s,witness(B,s))

for h in (6,7):
    scan(h)
```
