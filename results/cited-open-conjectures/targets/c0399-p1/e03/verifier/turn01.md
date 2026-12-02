```python
from collections import Counter

V = ("b", "w", "c", "u", "v")
n = len(V)
black = tuple(V.index(v) for v in ("b", "c"))
white = tuple(i for i in range(n) if i not in black)
initial = (2, 1, 1, 1, 2)

B = [[0] * n for _ in V]
for a, b in (("b", "w"), ("c", "u"), ("c", "v")):
    i, j = V.index(a), V.index(b)
    B[i][j] += 1
    B[j][i] -= 1

def mutate_matrix(M, k):
    return [[-M[i][j] if k in (i, j) else
             M[i][j] + max(M[i][k], 0) * max(M[k][j], 0)
                     - max(-M[i][k], 0) * max(-M[k][j], 0)
             for j in range(n)] for i in range(n)]

for part in (black, white):
    M = B
    for k in part:
        M = mutate_matrix(M, k)
    assert M == [[-x for x in row] for row in B]

G = [[0] * n for _ in V]
D = [[0] * n for _ in V]
for i in range(n):
    for j in range(n):
        if B[i][j] > 0:
            direction = G if i in white else D
            direction[i][j] = direction[j][i] = B[i][j]
print("Gamma =", G, "Delta =", D)

def orbit(parts):
    x = initial
    seen = set()
    history = []
    while x not in seen:
        seen.add(x)
        assert len(seen) <= 1000, "No repeat within search bound"
        comparisons = [None] * n
        for part in parts:
            y = list(x)
            for k in part:
                g = sum(G[i][k] * x[i] for i in range(n))
                d = sum(D[i][k] * x[i] for i in range(n))
                comparisons[k] = (g, d)
                y[k] = max(g, d) - x[k]
            x = tuple(y)
        history.append((x, comparisons))
    assert x == initial
    return history

def counts(history, indices):
    c = Counter()
    for _, comparisons in history:
        for i in indices:
            g, d = comparisons[i]
            c["red" if g > d else "blue" if g < d else "tie"] += 1
    return {key: c[key] for key in ("red", "blue", "tie")}

H = orbit((black, white))
unseen = set(range(n))
while unseen:
    component = {min(unseen)}
    todo = list(component)
    while todo:
        i = todo.pop()
        for j in unseen - component:
            if B[i][j]:
                component.add(j)
                todo.append(j)
    unseen -= component
    I = sorted(component)
    p = next(r for r, (x, _) in enumerate(H, 1)
             if all(x[i] == initial[i] for i in I))
    print("component", tuple(V[i] for i in I), "first return", p, counts(H[:p], I))
    for x, comparisons in H[:p]:
        print("  delta sums", tuple(comparisons[i][1] for i in I),
              "end state", tuple(x[i] for i in I))

print("black first:", len(H), counts(H, range(n)))
reverse = orbit((white, black))
print("white first:", len(reverse), counts(reverse, range(n)))
```
