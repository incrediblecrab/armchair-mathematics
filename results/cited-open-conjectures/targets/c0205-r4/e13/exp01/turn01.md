```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement, groupby, product
from math import comb, factorial, prod

import networkx as nx
import numpy as np

N = 15
FULL = (1 << N) - 1
profiles = [(6, 9, 13), (6, 9, 12), (7, 8, 13), (7, 8, 12), (7, 8, 11)]

# Test a necessary condition for joining marks BEFORE enumerating port choices.
# A mark is named Q if X is contained in Q, P if Y is contained in P.
# At a common head the two X shores must be disjoint; at a common tail
# the two Y shores must be disjoint (Lemma 2.1).
def local_tables(q):
    Q = (1 << q) - 1
    P = FULL ^ Q
    table = {}
    for common in ("head", "tail"):
        edges = [(0, q), (1, q) if common == "head" else (0, q + 1)]
        choices = []
        for i, (u, v) in enumerate(edges):
            U, V = 1 << u, 1 << v
            u2, v2 = edges[1-i]
            sets = {"Q": set(), "P": set()}
            for a, b in combinations((j for j in range(N) if j not in (u, v)), 2):
                S = (1 << a) | (1 << b)
                free = FULL ^ (U | V | S)
                sub = free
                while True:
                    X = sub | U
                    Y = FULL ^ (X | S)
                    x, y = X.bit_count(), Y.bit_count()
                    # A nonspecial vertex on X can send only into X or S;
                    # dually on Y. Only u->v can cross.
                    ok = (x + 2 >= 4 and y + 2 >= 4
                          and (x + 1 >= 4 or not (X & Q & ~U))
                          and (y + 1 >= 4 or not (Y & P & ~V))
                          and not ((X >> u2) & (Y >> v2) & 1))
                    if ok:
                        shore = X if common == "head" else Y
                        if not X & P:
                            assert x >= 3
                            sets["Q"].add(shore)
                        if not Y & Q:
                            assert y >= 3
                            sets["P"].add(shore)
                    if sub == 0:
                        break
                    sub = (sub - 1) & free
            choices.append(sets)

        for right in "QP":
            # z[M] iff M contains some right-hand shore.
            z = np.zeros(1 << N, dtype=np.bool_)
            z[list(choices[1][right])] = True
            for j in range(N):
                w = 1 << j
                blocks = z.reshape(-1, 2*w)
                blocks[:, w:] |= blocks[:, :w]
            for left in "QP":
                table[common, left, right] = any(
                    z[FULL ^ s] for s in choices[0][left]
                )
    allowed = sorted(k for k, v in table.items() if v)
    print("q =", q, "allowed incident mark pairs:", allowed, flush=True)
    assert allowed == [("head", "Q", "Q"), ("tail", "P", "P")]
    return table

tables = {q: local_tables(q) for q in (9, 8)}

# Enumerate all color-preserving isomorphism classes of tree components,
# including both colors of isolated vertex. Root canonically at the center
# (the Q center if bicentered). Compute each automorphism order exactly.
types = defaultdict(dict)
for m in range(1, 15):
    graphs = [nx.empty_graph(1)] if m == 1 else nx.nonisomorphic_trees(m)
    for G in graphs:
        base = nx.algorithms.bipartite.color(G)
        centers = nx.center(G)
        leaves = sum(d == 1 for _, d in G.degree())
        for flip in (0, 1):
            col = {v: c ^ flip for v, c in base.items()}  # Q=0, P=1
            q0 = sum(c == 0 for c in col.values())
            p0 = m - q0
            if p0 > 7 or q0 > 9:
                continue
            root = min(centers, key=col.get)

            def rooted(v, parent):
                branches = [rooted(w, v) for w in G[v] if w != parent]
                sig = tuple(sorted(s for s, _ in branches))
                aut = prod(a for _, a in branches) * prod(
                    factorial(n) for n in Counter(sig).values()
                )
                return (col[v], sig), aut

            sig, aut = rooted(root, None)
            degrees = tuple(tuple(sorted(G.degree(v) for v in G if col[v] == c))
                            for c in (0, 1))
            data = (aut, leaves, degrees)
            previous = types[p0, q0].setdefault(sig, data)
            assert previous == data

def cayley(a, b):
    if min(a, b) == 0:
        return int(a + b == 1)
    return a**(b-1) * b**(a-1)

for a in range(8):
    for b in range(10):
        if not 1 <= a+b <= 14:
            continue
        mass = sum(factorial(a)*factorial(b)//t[0]
                   for t in types.get((a, b), {}).values())
        assert mass == cayley(a, b), (a, b, mass)

catalog = {k: list(v.values()) for k, v in types.items()}
keys = sorted(catalog)

@cache
def splits(a, b, c, start=0):
    if not c:
        return [()] if a == b == 0 else []
    if c == 1:
        return [((a,b),)] if (a,b) in catalog and (a,b) >= keys[start] else []
    out = []
    for j in range(start, len(keys)):
        i, k = keys[j]
        if i <= a and k <= b and a+b-i-k >= c-1:
            out.extend(((i,k),) + s for s in splits(a-i, b-k, c-1, j))
    return out

# Independent labeled count by the component of a specified vertex.
@cache
def labeled(a, b, c):
    if not c:
        return int(a == b == 0)
    if a+b < c:
        return 0
    if not a:
        return int(b == c)
    return sum(comb(a-1, i-1)*comb(b,j)*cayley(i,j)*labeled(a-i,b-j,c-1)
               for i in range(1,a+1) for j in range(b+1))

# The local table forces every nontrivial component to have a single mark
# color, by propagation along adjacent edges. Test both colors. At a head
# receiving Q marks, its d disjoint pure shores require at least 3d Q;
# at a tail receiving P marks the analogous requirement is 3d P.
def component_flags(key, data, p, q):
    a,b = key
    _, leaves, (dq,dp) = data
    size_ok = a+b == 1 or (a+b+leaves <= 11 and max(a,b) <= 5)
    mono_ok = cap_ok = False
    for side in "QP":
        compat = all(d < 2 or tables[q][common,side,side]
                     for common,ds in (("tail",dq),("head",dp)) for d in ds)
        mono_ok |= compat
        cap_ok |= compat and (3*max(dp, default=0) <= q if side == "Q"
                              else 3*max(dq, default=0) <= p)
    return size_ok, mono_ok, cap_ok

print("p q h | all_classes labeled_mass size_sieve size+incident size+incident+capacity",
      flush=True)
for p,q,h in profiles:
    mass = 0
    counts = [0]*4
    flags = {key: [component_flags(key,t,p,q) for t in ts]
             for key,ts in catalog.items()}
    for part in splits(p,q,N-h):
        groups = [(key,len(list(g))) for key,g in groupby(part)]
        pools = []
        for key,mult in groups:
            pool = []
            for ids in combinations_with_replacement(range(len(catalog[key])),mult):
                aut = (prod(catalog[key][i][0] for i in ids) *
                       prod(factorial(n) for n in Counter(ids).values()))
                f = tuple(all(flags[key][i][j] for i in ids) for j in range(3))
                pool.append((aut,f))
            pools.append(pool)
        for forest in product(*pools):
            den = prod(t[0] for t in forest)
            weight, rem = divmod(factorial(p)*factorial(q), den)
            assert rem == 0
            mass += weight
            counts[0] += 1
            size, mono, cap = (all(t[1][j] for t in forest) for j in range(3))
            counts[1] += size
            counts[2] += size and mono
            counts[3] += size and cap
            # Also check the new obstruction independently of the old size sieve.
            assert not cap, (p,q,h,part,forest)
    assert mass == labeled(p,q,N-h), (mass,labeled(p,q,N-h))
    print(p,q,h,"|",counts[0],mass,*counts[1:],flush=True)
```
