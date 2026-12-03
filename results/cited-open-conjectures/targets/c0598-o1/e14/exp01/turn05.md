```python
from itertools import combinations, permutations, product

R = set(range(4, 9))
K = set(range(4))
edges = list(combinations(range(4, 9), 2))

def seed(a, b, code):
    A = [set() for _ in range(9)]
    E = list(combinations(range(4), 2))
    E += [e for i, e in enumerate(edges) if (code >> i) & 1]
    E += [(j, r) for r, marks in enumerate(
        [{2}]*a + [{3}]*b + [{2,3}]*(5-a-b), 4) for j in marks]
    for x, y in E:
        A[x].add(y)
        A[y].add(x)
    return A

def extend(A, nbrs):
    n = len(A)
    return [s | ({n} if i in nbrs else set()) for i, s in enumerate(A)] + [set(nbrs)]

def induced_path(A):
    for six in combinations(range(len(A)), 6):
        H = set(six)
        deg = {v: len(A[v] & H) for v in H}
        if sorted(deg.values()) != [1,1,2,2,2,2]:
            continue
        path = [min(v for v in H if deg[v] == 1)]
        while nxt := (H & A[path[-1]]) - set(path):
            path.append(min(nxt))
        if len(path) == 6:
            return tuple(path)
    return None

def analyze(A, possible_territory_neighbors=None):
    N = [s | {x} for x,s in enumerate(A)]
    assert set(range(len(A))) - (N[0] | N[1]) == R
    S = {(x,r) for x in range(len(A)) for r in R - N[x]}
    while True:
        removed = {(x,r) for x,r in S if any(
            not any((y,t) in S for t in N[r] & R) for y in N[x])}
        if not removed:
            break
        S -= removed
    D = [set() for _ in range(4)]
    obstructions = {}
    for r in range(4,len(A)):
        color = A[r] & K
        if len(color) != 1:
            continue
        i = next(iter(color))
        for y in range(len(A)):
            if not any(all(t in N[s] for s,t in zip(src, (0,1,y)))
                       for src in permutations(K-{i})):
                continue
            fiber = {t for z,t in S if z == y}
            if not N[r] & fiber:
                obstructions[r] = (y, sorted(fiber))
                break
        else:
            D[i].add(r)
    if possible_territory_neighbors is not None:
        for i in (2,3):
            D[i] &= possible_territory_neighbors
    while True:
        new = [{r for r in D[i] if all(A[r] & D[j] for j in {2,3}-{i})}
               for i in range(4)]
        if new == D:
            break
        D = new
    required = set(range(9,len(A)))
    ok = bool(D[2] and D[3] and required <= (D[0] | D[1]))
    return ok, [sorted(s) for s in D], obstructions

# Every winning 0-private vertex must have an adjacent winning 1-private
# reply. The singly feasible types for color 1 equal those for color 0 by
# swapping marks 0,1. Thus only these pairs of types need ever be joined.
for a,b,code in [(2,2,316),(2,3,220)]:
    A = seed(a,b,code)
    types = []
    for m in range(32):
        T = {r for r in R if (m >> (r-4)) & 1}
        B = extend(A, {0} | T)
        if induced_path(B) is None and analyze(B)[0]:
            types.append(T)
    cover = set().union(*types)
    print("seed",code,"singly feasible territory-neighbor sets:",[sorted(s) for s in types])
    surviving_pairs = []
    for X,Y in product(types,repeat=2):
        B = extend(extend(A,{0}|X),{1,9}|Y)
        p = induced_path(B)
        if p:
            print(" pair",sorted(X),sorted(Y),"induced P6",p)
            continue
        ok,D,bad = analyze(B,cover)
        print(" pair",sorted(X),sorted(Y),"domains",D,
              "direct parking obstructions (robber: (destination,fiber))",bad)
        if ok:
            surviving_pairs.append((sorted(X),sorted(Y)))
    print("surviving adjacent opposite-color pairs:",surviving_pairs)
```
