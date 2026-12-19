```python
from collections import Counter, deque

O = (0, 0)
bound = 36

def act(s, p):
    i, j = p
    return ((1-i, j), (j, i), (i, -j))[s]

# Prepending s to a shortest word gives D[s*u] = D[u] union s(D[u]).
word, D = {O: ()}, {O: {O}}
queue = deque([O])
while queue:
    p = queue.popleft()
    if len(word[p]) == bound:
        continue
    for s in range(3):
        y = act(s, p)
        if y not in word:
            word[y] = (s,) + word[p]
            D[y] = D[p] | {act(s, a) for a in D[p]}
            queue.append(y)

rank = {p: len(w) for p, w in word.items()}
layers = Counter(rank.values())
assert len(word) == 247
assert all(layers[d] == d//3 + 1 for d in range(bound+1))

# Independent order check: balanced 4-runner abacus, empty beads at -1,-2,...
# The runner charges transform under the folded residue actions as (i,j,-j,-i).
def core(p):
    i, j = p
    charges = (i, j, -j, -i)
    m = 1 + max(map(abs, p))
    beads = sorted((4*k+r for r, c in enumerate(charges)
                    for k in range(-m, c)), reverse=True)
    rows = [b+n for n, b in enumerate(beads, 1)]
    assert len(rows) == 4*m and min(rows) >= 0
    return tuple(a for a in rows if a)

cores = {p: core(p) for p in word}
for y, shape in cores.items():
    by_containment = {p for p, small in cores.items()
                      if len(small) <= len(shape)
                      and all(a <= b for a, b in zip(small, shape))}
    assert D[y] == by_containment, (y, D[y] ^ by_containment)

def lines(p):
    i, j = p
    return i, j, i-j, i+j

keys = {p: lines(p) for p in word}
up = {}
for p in word:
    neighbors = {y for y in word if y != p
                 and any(a == b for a, b in zip(keys[p], keys[y]))}
    down = neighbors & D[p]
    up[p] = {y for y in neighbors if p in D[y]}
    assert neighbors == down | up[p] and len(down) == rank[p]

def record(u, p, z, q):
    def describe(a):
        return {"point": a, "word": word[a], "rank": rank[a], "defect": q[a]}
    return {"top": describe(u), "start": describe(p), "positive": describe(z),
            "start_core": cores[p], "positive_core": cores[z],
            "upward_neighbors": [(a, q[a]) for a in
                                 sorted(up[p] & D[u], key=lambda a: (rank[a], a))]}

hist = Counter()
total_pairs = positive_pairs = positive_tops = tested_tops = 0
first_witness = first_test = None
for u, I in D.items():
    occupancy = [Counter(keys[p][k] for p in I) for k in range(4)]
    q = {p: sum(occupancy[k][a] for k, a in enumerate(keys[p])) - 4 - rank[u]
         for p in I}
    assert q[u] == 0 and min(q.values()) >= 0
    assert all(q[p] == rank[p] + len(up[p] & I) - rank[u] for p in I)
    positive = {p for p in I if q[p] > 0}
    starts = {p for z in positive for p in D[z] if q[p] == 0}
    total_pairs += len(I)
    positive_pairs += len(positive)
    positive_tops += bool(positive)
    tested_tops += bool(starts)
    for p in sorted(starts, key=lambda a: (rank[a], a)):
        n = len(up[p] & positive)
        hist[n] += 1
        if first_test is None or (n == 0 and first_witness is None):
            z = min((z for z in positive if p in D[z]), key=lambda a: (rank[a], a))
            example = record(u, p, z, q)
            if first_test is None:
                first_test = example
            if n == 0 and first_witness is None:
                first_witness = example

print("bound, tops, (top,point) pairs:", bound, len(word), total_pairs)
print("tops with positive defect, positive (top,point) pairs:", positive_tops, positive_pairs)
print("tops and (top,start) pairs with zero start below a positive:", tested_tops, sum(hist.values()))
print("positive upward coset neighbor count -> number of tested starts:", sorted(hist.items()))
print("counterexample count:", hist[0])
print("first counterexample:" if first_witness else "first nonvacuous test:",
      first_witness if first_witness else first_test)
```
