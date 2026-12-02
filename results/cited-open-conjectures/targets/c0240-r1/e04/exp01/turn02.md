```python
from itertools import combinations, combinations_with_replacement
from math import gcd
from collections import Counter
import networkx as nx

# The all-order computation counted exactly this many signatures with pool size >= 33.
target = {"5": 2, "4+1": 5, "3+2": 7, "full3+1+1": 6, "full2+full2+1": 4}
found = {name: set() for name in target}
types = Counter()
triples = list(combinations_with_replacement(range(5), 3))

def shapes(n):
    for h in range(1, n):
        if n // gcd(n, h) >= 5:
            yield "5", tuple(i*h % n for i in range(5))
        for r in range(n):
            if n // gcd(n, h) >= 4:
                yield "4+1", (0, h, 2*h % n, 3*h % n, r)
            if n // gcd(n, h) >= 3:
                yield "3+2", (0, h, 2*h % n, r, (r+h) % n)
    if n % 3 == 0:
        h = n // 3
        for r in range(n):
            for s in range(n):
                yield "full3+1+1", (0, h, 2*h, r, s)
    if n % 2 == 0:
        h = n // 2
        for r in range(n):
            for s in range(n):
                yield "full2+full2+1", (0, h, r, (r+h) % n, s)

def canonical(n, D, h):
    # Translating D does not change the host collection. Swapping the two
    # anchor points replaces h by -h after a common translation.
    return (n, *min((tuple(sorted(u*(x-d) % n for x in D)),
                     min(u*h % n, -u*h % n))
                    for u in range(1, n) if gcd(u, n) == 1 for d in D))

def pool(n, D, h):
    hosts = {sum(1 << ((d+s) % n) for d in D) for s in range(n)}
    anchor = 1 | (1 << h)
    anchored = [H for H in hosts if H & anchor == anchor]
    if len(anchored) < 3:
        return [], hosts
    masks = set()
    for H in anchored:
        X = H
        while True:
            masks.add(X)
            if not X:
                break
            X = (X-1) & H
    return sorted(X for X in masks if sum(X & H == X for H in hosts) >= 3), hosts

cache = {}
for n in range(5, 37):
    for name, D in shapes(n):
        if len(found[name]) == target[name] or len(set(D)) != 5 or gcd(n, *D) != 1:
            continue
        key = (n, tuple(sorted(D)), D[1])
        if key not in cache:
            cache[key] = len(pool(*key)[0])
        if cache[key] < 33:
            continue
        ids = {}
        sig = tuple(ids.setdefault((D[i]+D[j]+D[k]) % n, len(ids)) for i,j,k in triples)
        if sig not in found[name]:
            found[name].add(sig)
            types[canonical(n, D, D[1])] += 1
    if all(len(found[name]) == t for name,t in target.items()):
        break

print("Recovered large-pool signatures:", {k: len(v) for k,v in found.items()},
      "expected:", target)
for (n,D,h), multiplicity in sorted(types.items()):
    P, hosts = pool(n,D,h)
    bad = nx.Graph()
    bad.add_nodes_from(P)
    for X,Y in combinations(P, 2):
        U = X | Y
        if all(U & H != U for H in hosts):
            bad.add_edge(X,Y)
    M = sorted(tuple(sorted(e)) for e in nx.max_weight_matching(bad, maxcardinality=True))
    cert = M[:len(P)-32]
    used = [X for edge in cert for X in edge]
    assert len(used) == len(set(used)) and all(X in P for X in used)
    assert all(not any((X | Y) & H == (X | Y) for H in hosts) for X,Y in cert)
    print("n,D,h =", (n,D,h), "signatures =", multiplicity, "pool =", len(P),
          "upper bound by matching =", len(P)-len(M),
          "incompatible disjoint pairs (integer subset masks) for bound 32 =", cert)
assert all(len(found[name]) == t for name,t in target.items())
```
