```python
from itertools import combinations
from collections import Counter

V = frozenset(range(12))
X = frozenset({0, 1, 2, 6, 7, 8})
Y = V - X
B = {(u, (u+d) % 12) for u in V for d in (-1, 1)}
C = {(u, v) for u in V for v in V if u != v and (u, v) not in B
     and not (u in X and v in Y)}
r = {u: 1 if u in X else 2 for u in V}
c = {v: 2 if v in X else 1 for v in V}

def allowed(P, Q):
    return {(u,v) for u,v in C if u not in P or v not in Q}

survivors = set()
for pair in combinations(sorted(V), 2):
    S = frozenset(pair)
    live = V - S
    for size in range(1, len(live)):
        for t in combinations(sorted(live), size):
            P = frozenset(t)
            Q = live - P
            base = [(u,v) for u,v in B if u in P and v in Q]
            if len(base) != 1:
                continue
            u, v = base[0]
            if u not in Y or v not in X:
                continue
            A = allowed(P, Q)
            nr, nc = Counter(a for a,b in A), Counter(b for a,b in A)
            if all(nr[i] >= r[i] and nc[i] >= c[i] for i in V):
                survivors.add(((u,v), S, P))
assert len(survivors) == 8

def orbit(e, S, P):
    Q = V - S - P
    for sign in (-1, 1):
        for shift in range(12):
            f = lambda i: (shift + sign*i) % 12
            image = frozenset(map(f, X))
            if image not in (X, Y):
                continue
            rev = image == Y
            yield (tuple(map(f, e[::-1] if rev else e)),
                   frozenset(map(f, S)), frozenset(map(f, Q if rev else P)))

todo = survivors.copy()
while todo:
    e, S, P = min(todo, key=lambda a: (a[0], sorted(a[1]), sorted(a[2])))
    equiv = set(orbit(e, S, P))
    assert equiv <= survivors
    todo -= equiv
    Q = V - S - P
    A = allowed(P, Q)
    print("orbit size", len(equiv), "arc", e, "S", sorted(S),
          "P", sorted(P), "Q", sorted(Q))
    for size in range(2, 13):
        found = False
        for T in combinations(sorted(V), size):
            for side, pairs, demand, cap in (
                ("tails", A, r, c),
                ("heads", {(v,u) for u,v in A}, c, r),
            ):
                need = sum(demand[i] for i in T)
                slots = Counter(v for u,v in pairs if u in T)
                usable = {v:min(n, cap[v]) for v,n in sorted(slots.items())}
                if sum(usable.values()) < need:
                    print("Hall obstruction:", side, T, "need", need,
                          "opposite-side capacities", usable,
                          "total", sum(usable.values()))
                    found = True
                    break
            if found:
                break
        if found:
            break
    assert found
```
