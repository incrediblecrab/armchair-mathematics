```python
from itertools import combinations
from collections import Counter

V = range(1, 12)
def layer(k):
    return [frozenset(c) for c in combinations(V, k)]
def show(A):
    return tuple(sorted(A))

fours, fives, sixes = map(layer, (4, 5, 6))
hosts = [
    [(1,2,3), (1,4,5), (2,4,6)],
    [(1,2,3), (1,4,5), (2,6,7)],
    [(1,2,3), (1,2,4), (1,3,5), (1,4,6)],
]
for edges in hosts:
    H = list(map(frozenset, edges))
    F = {A for A in fours if any(E <= A for E in H)}
    F.update(A for A in sixes if not any(E <= A for E in H))
    print("H =", edges)
    while True:
        budget = len(F) - 331
        best_key = None
        for S in fives:
            counts = Counter(A & S for A in F)
            if len(counts) != 32:
                continue
            affordable = [T for T, c in counts.items() if c <= budget]
            key = (len(affordable), -min(counts.values()), show(S))
            if best_key is None or key < best_key:
                best_key = key
                witness, multiplicities, choices = S, counts, affordable
        assert best_key is not None
        print("size, budget, shattered S:", len(F), budget, show(witness))
        print("trace multiplicity -> number of traces:",
              sorted(Counter(multiplicities.values()).items()))
        if not choices:
            print("No affordable deletion class.")
            break
        assert len(choices) == 1
        T = choices[0]
        forced = {A for A in F if A & witness == T}
        print("only affordable trace:", show(T),
              "forced deletions:", sorted(map(show, forced)))
        F -= forced
```
