```python
from itertools import combinations, permutations

def cycle_labels(p):
    label = [-1] * len(p)
    count = 0
    for i in range(len(p)):
        if label[i] != -1:
            continue
        j = i
        while label[j] == -1:
            label[j] = count
            j = p[j]
        assert j == i
        count += 1
    return label, count

def cycle_mapping(n, A, S):
    V = set(range(n))
    A, S = set(A), set(S)
    B = V - A
    assert len(A) == len(S) and A != S
    p = [-1] * n
    for tails, heads in ((A, S), (B, V - S)):
        for i, j in zip(sorted(tails), sorted(heads), strict=True):
            p[i] = j
    label, count = cycle_labels(p)
    while count > 1:
        # Without a mergeable pair, A lies in one cycle and B in one
        # cycle. Since some edge goes from A to S\A, these coincide.
        i, j = next((i, j) for group in (A, B)
                    for i, j in combinations(sorted(group), 2)
                    if label[i] != label[j])
        p[i], p[j] = p[j], p[i]
        label, new_count = cycle_labels(p)
        assert new_count == count - 1
        count = new_count
    assert {p[i] for i in A} == S
    return tuple(p)

n = 6
A = (0, 1, 2)
B = (3, 4, 5)
heads = [S for S in combinations(range(n), len(A)) if S != A]
witnesses = [cycle_mapping(n, A, S) for S in heads]
rows = [tuple(p[i] for i in A) for p in witnesses]
cols = [tuple(p[i] for i in B) for p in witnesses]

# Independently expand the directed Hamiltonian-cycle polynomial.
# Starting each cyclic order at 0 counts every cycle exactly once.
coeff = {}
for rest in permutations(range(1, n)):
    order = (0,) + rest
    p = [-1] * n
    for i, j in zip(order, order[1:] + (0,)):
        p[i] = j
    key = tuple(p)
    coeff[key] = coeff.get(key, 0) + 1

M = [[coeff.get(row + col, 0) for col in cols] for row in rows]
assert len(M) == 19
assert M == [[int(i == j) for j in range(19)] for i in range(19)]

digits = lambda xs: ''.join(map(str, xs))
print("S    heads at 012   heads at 345   coefficient row")
for S, row, col, entries in zip(heads, rows, cols, M):
    print(f"{digits(S)}       {digits(row)}            {digits(col)}        {digits(entries)}")
```
