```python
from itertools import combinations
from collections import Counter
import networkx as nx

def cycles(n, gaps):
    for start in range(n):
        missing = set()
        j = start
        for g in gaps:
            missing.add(j)
            j = (j + g) % n
        assert j == start and len(missing) == len(gaps)
        yield frozenset(set(range(n)) - missing)

def masks(x):
    if x == 2:
        patterns = [(1,) + (3,)*21]
        patterns += [(2,) + (3,)*i + (2,) + (3,)*(20-i) for i in range(21)]
        return {J for p in patterns for J in cycles(64, p)
                if all(63-j in J for j in J)}
    out = set()
    for K in cycles(32, (2,) + (3,)*10):
        S = {2*j for j in K}
        out.add(frozenset(S | {63-j for j in S}))
    return out

FULL = (1 << 256) - 1
def shift(B, a):
    return ((B >> a) | (B << (256-a))) & FULL

def cube(A):
    B = sum(1 << a for a in A)
    for a in A:
        H = B & shift(B, a)
        todo = H
        while todo:
            bit = todo & -todo
            b = bit.bit_length()-1
            W = H & shift(H, b)
            if W:
                return a, b, (W & -W).bit_length()-1
            todo ^= bit
    return None

def rep(e):
    e %= 256
    return min(e, (-e) % 256)

reps = set(range(2, 129, 2))
orbit = {e: {e, (-e) % 256} for e in reps}
def bound(x, J):
    O = {i for i in range(1, 256, 2) if ((i-1)//2) % 64 in J}
    assert len(O) == 84
    OB = sum(1 << a for a in O)
    forced = {x, 2*x}
    base = O | orbit[x] | orbit[2*x]
    if cube(base) is not None:
        return ("base cube", 0, 0)
    # If |E| >= 77, E contains b,b+e for every even e.
    # An odd link of size >64 must contain c,c+b, yielding B3(e,b,c).
    P = {e for e in reps if (OB & shift(OB,e)).bit_count() <= 64
         and cube(base | orbit[e]) is None}
    if not forced <= P:
        return ("forced exclusion", 0, 0)
    # With one odd generator, each odd parallelogram forbids the
    # even Schur triple {a,b,a+b}. Keep the resulting binary conflicts.
    G = nx.Graph()
    G.add_nodes_from(P - forced)
    evens = sorted(set.union(*(orbit[e] for e in P)))
    for i, a in enumerate(evens):
        H = OB & shift(OB, a)
        for b in evens[i:]:
            t = rep(a+b)
            if t not in P or not (H & shift(H, b)):
                continue
            free = {rep(a), rep(b), t} - forced
            assert len(free) >= 2
            if len(free) == 2:
                u, v = sorted(free)
                G.add_edge(u, v, weight=min(len(orbit[u]), len(orbit[v])))
    matching = nx.max_weight_matching(G)
    cap = sum(map(lambda e: len(orbit[e]), P))
    loss = sum(G[u][v]["weight"] for u, v in matching)
    return ("bounded", cap, cap-loss)

for x in (2, 4):
    Js = sorted(masks(x), key=sorted)
    assert len(Js) == {2:12, 4:32}[x]
    results = [bound(x, J) for J in Js]
    print("x =", x, "masks =", len(Js), "certificate histogram (status, single-orbit cap, matching cap):")
    print(sorted(Counter(results).items()))
    print("masks not yet excluded:", [i for i, r in enumerate(results) if r[2] >= 77])
```
