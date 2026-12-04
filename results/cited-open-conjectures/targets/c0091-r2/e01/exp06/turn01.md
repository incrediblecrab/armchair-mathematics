```python
import itertools as it
import tempfile
from functools import lru_cache
import numpy as np

# u_i=i, v_i=5+i. A state lists the four left ends, then the four right ends.
def edge(a, b):
    return tuple(sorted((a, b)))

P = {edge(i, (i+1)%5) for i in range(5)}
P |= {edge(5+i, 5+(i+2)%5) for i in range(5)}
P |= {(i, 5+i) for i in range(5)}
V = tuple(i for i in range(10) if i not in (0, 5))
H = {e for e in P if set(e) <= set(V)}
ports = (1, 4, 7, 8)
start = (2, 3, 6, 9)
cuts = [e+f for e, f in it.combinations(sorted(H), 2) if set(e).isdisjoint(f)]

def canon(t):
    d = {}
    return tuple(d.setdefault(x, len(d)) for x in t)

def enc(t):
    return sum(int(x) << (2*i) for i, x in enumerate(t))

lookup = np.full(65536, -1, dtype=np.int32)
ids = {}
states = []
for t in it.product(range(4), repeat=8):
    if any(t[i] == t[i+4] for i in range(4)):
        continue
    s = canon(t)
    if s not in ids:
        ids[s] = len(states)
        states.append(s)
    lookup[enc(t)] = ids[s]
n = len(states)

orders = [a+b for x,y in [((0,1),(2,3)), ((2,3),(0,1))]
          for a in (x,x[::-1]) for b in (y,y[::-1])]
perms = np.array([[ids[canon(tuple(s[i] for i in o) + tuple(s[4+i] for i in o))]
                   for s in states] for o in orders])
inverses = np.argsort(perms, axis=1)

@lru_cache(None)
def internal(m):
    def generate(t, k):
        if len(t) == m:
            yield t
        else:
            for x in range(min(4, k+1)):
                yield from generate(t+(x,), max(k, x+1))
    return np.array(list(generate((), 0)), dtype=np.int8)

@lru_cache(None)
def options(center, known, slots):
    return np.array([sum(x << (2*j) for j,x in zip(slots, xs))
                     for xs in it.product(range(4), repeat=len(slots))
                     if center not in xs and len(set(known+xs)) == 2], dtype=np.int32)

def transfer(vertices, edges, left, right):
    ix = {v:i for i,v in enumerate(vertices)}
    nbr = [[] for _ in vertices]
    slots = [[] for _ in vertices]
    for a,b in edges:
        nbr[ix[a]].append(ix[b])
        nbr[ix[b]].append(ix[a])
    for i,v in enumerate(left):
        slots[ix[v]].append(i)
    for i,v in enumerate(right):
        slots[ix[v]].append(4+i)
    assert all(len(a)+len(b)==3 for a,b in zip(nbr, slots))
    c = internal(len(vertices))
    ok = np.ones(len(c), dtype=bool)
    for a,b in edges:
        ok &= c[:,ix[a]] != c[:,ix[b]]
    for i,ns in enumerate(nbr):
        if not slots[i]:
            a,b,d = (c[:,j] for j in ns)
            ok &= ((a==b).astype(int)+(a==d)+(b==d)) == 1
    mat = np.zeros((n if left else 1, n if right else 1), dtype=bool)
    for row in c[ok].tolist():
        ext = np.array([0], dtype=np.int32)
        for i,ss in enumerate(slots):
            if ss:
                vals = options(row[i], tuple(row[j] for j in nbr[i]), tuple(ss))
                ext = (ext[:,None] + vals).ravel()
        li = lookup[(ext & 255) + (enc(row[ix[v]] for v in left)<<8)] if left else 0
        ri = lookup[(ext & 65280) + enc(row[ix[v]] for v in right)] if right else 0
        assert np.min(li) >= 0 and np.min(ri) >= 0
        mat[li,ri] = True
    return mat

def removed(t):
    return {edge(*t[:2]), edge(*t[2:])}

S = transfer(tuple(range(10)), P-removed(start), (), start)[0]
F = transfer(V, H, ports, ())[:,0]
M = np.array([transfer(V, H-removed(q), ports, q) for q in cuts])
print("states, unordered cuts, letters:", n, len(cuts), 8*len(cuts))
print("left cap, right cap, empty-word intersection:", S.sum(), F.sum(), (S&F).sum())
print("transition counts range:", min(m.sum() for m in M), max(m.sum() for m in M))

# Forward: C subset S and C subset image_a(C) for every letter suffices.
# Backward: C subset F and C subset preimage_a(C) for every letter suffices.
for backward in (False, True):
    C = (F if backward else S).copy()
    sizes = [int(C.sum())]
    while C.any():
        D = C.copy()
        for m in M:
            if backward:
                for p in perms:
                    D &= m[:, C[p]].any(axis=1)
            else:
                img = m[C].any(axis=0)
                D &= img[inverses].all(axis=0)
            if not D.any():
                break
        sizes.append(int(D.sum()))
        if np.array_equal(D,C):
            break
        C = D
    overlap = C & (S if backward else F)
    print("backward" if backward else "forward", "core sizes", sizes,
          "opposite-cap intersection", int(overlap.sum()),
          "first common state", next((states[i] for i in np.flatnonzero(overlap)), None))

with tempfile.NamedTemporaryFile(prefix="petersen_chains_", suffix=".npz", delete=False) as f:
    np.savez_compressed(f, M=M, S=S, F=F, perms=perms, states=states, cuts=cuts, orders=orders)
    print("tables:", f.name)
```
