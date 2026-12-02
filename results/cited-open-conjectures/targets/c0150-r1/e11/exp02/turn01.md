```python
from collections import Counter
from functools import cache
import numpy as np

W = 24
colors = range(W + 1)

def mul(f, g):
    return np.convolve(f, g)[:W + 1]

@cache
def rooted(children):
    # F[c] counts proper colorings with root color c, modulo q^(W+1).
    F = np.eye(W + 1, dtype=object)
    for child in children:
        G, total = rooted(child)
        for c in colors:
            F[c] = mul(F[c], total - G[c])
    return F, F.sum(axis=0)

def tree(modules):
    leaf = ()
    return tuple((leaf,) * (a - 1) + ((leaf,) * (b - 1),) for a, b in modules)

def layer(modules):
    return Counter(tuple(sorted([1, a, b] + [u + v for j, (u, v) in
                        enumerate(modules) if i != j]))
                   for i, (a, b) in enumerate(modules))

print("t order first_different_weight left_count right_count left_minus_right")
for t in range(13):
    L = ((9+t, 2), (6+t, 3), (7+t, 5))
    R = ((6+t, 5), (7+t, 2), (9+t, 3))
    if t == 0:
        print("specified cut layer at t=0, left:", dict(layer(L)))
        print("specified cut layer at t=0, right:", dict(layer(R)))
    l, r = rooted(tree(L))[1], rooted(tree(R))[1]
    d = next((w for w in colors if l[w] != r[w]), None)
    if d is None:
        print(t, 33+3*t, "tie through", W)
    else:
        print(t, 33+3*t, d, l[d], r[d], l[d]-r[d])
```
