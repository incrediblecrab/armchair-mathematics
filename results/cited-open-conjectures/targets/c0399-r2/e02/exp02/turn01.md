```python
from collections import Counter
from itertools import product

V = "12345cabd"
black, white = "135c", "24abd"
primes = (2, 3, 5, 7, 11, 13, 17, 19, 23)

def adjacency(edges):
    neighbors = {v: set() for v in V}
    for u, v in edges:
        assert (u in black) != (v in black)
        neighbors[u].add(v)
        neighbors[v].add(u)
    return neighbors

G = adjacency(["12", "23", "34", "45", "ca", "cb", "cd"])
D = adjacency(["1d", "5d", "2c", "4c", "3a", "3b"])

# For symmetric adjacency matrices, (GD)[i,j] counts these common neighbors.
comm = [len(G[i] & D[j]) - len(D[i] & G[j]) for i in V for j in V]
print("Max absolute commutator entry:", max(map(abs, comm)))
assert not any(comm)

def components(A):
    unseen = set(V)
    result = []
    for root in V:
        if root not in unseen:
            continue
        component, stack = set(), [root]
        unseen.remove(root)
        while stack:
            v = stack.pop()
            component.add(v)
            new = A[v] & unseen
            unseen -= new
            stack.extend(new)
        result.append(("".join(v for v in V if v in component),
                       sorted(len(A[v]) for v in component)))
    return result

print("Red components and degrees:", components(G))
print("Blue components and degrees:", components(D))
assert [d for _, d in components(G)] == [[1, 1, 2, 2, 2], [1, 1, 1, 3]]
assert [d for _, d in components(D)] == [[1, 1, 2]] * 3

def belt(initial):
    x = dict(zip(V, initial))
    trace = []
    for _ in range(6 + 4):
        diff = {}
        for side in (black, white):
            update = {}
            for v in side:
                r = sum(x[u] for u in G[v])
                b = sum(x[u] for u in D[v])
                diff[v] = r - b
                update[v] = max(r, b) - x[v]
            x.update(update)
        trace.append(tuple(diff[v] for v in V))
    return tuple(x[v] for v in V), trace

pairs, totals = Counter(), Counter()
examples = {}
generic_by_shift = []
tested = returned = tied = 0
candidate = None
for shift in range(9):
    magnitudes = primes[shift:] + primes[:shift]
    generic = 0
    for signs in product((1, -1), repeat=9):
        initial = tuple(s * p for s, p in zip(signs, magnitudes))
        final, trace = belt(initial)
        tested += 1
        returned += (initial == final)
        if any(0 in row for row in trace):
            tied += 1
            continue
        generic += 1
        path = sum(d > 0 for row in trace for d in row[:5])
        fork = sum(d > 0 for row in trace for d in row[5:])
        pair = (path, fork)
        pairs[pair] += 1
        totals[path + fork] += 1
        if pair not in examples:
            examples[pair] = (initial, min(abs(d) for row in trace for d in row),
                              [sum(d > 0 for d in row) for row in trace])
        if initial == final and path + fork != 54 and candidate is None:
            candidate = (initial, final, pair, trace)
    generic_by_shift.append(generic)

print("Tested, returned after 10 sweeps, generic, excluded for ties:",
      tested, returned, sum(generic_by_shift), tied)
print("Generic by left shift 0..8:", generic_by_shift)
print("Generic red total -> frequency:", sorted(totals.items()))
print("Generic (path red, fork red) -> frequency:", sorted(pairs.items()))
if pairs:
    for pair in sorted({min(pairs), max(pairs)}):
        print("Example: subtotals, (initial, minimum absolute gap, reds per sweep):",
              pair, examples[pair])
print("Counterexample (initial, final, subtotals, 10 gap rows in vertex order):",
      candidate)
```
