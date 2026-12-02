REPORT:
**Problem 4.6 is false.** Take a hub and attach four disjoint paths of lengths \(1,2,12,15\) edges. The resulting 31-vertex spider has exactly one degree-4 vertex, and only the length-1 leg gives it a leaf neighbor. Cutting edges produced a connected partition for **all 6,842 integer partitions of 31**.

Of the 1,084 triples tested at orders \(22\) through \(45\), exactly three passed the screen using types whose parts differ by at most one. All three were CPET. An independent computation constructed and checked one edge-cut witness for every type:

| Leg lengths | Vertices | Singleton-free types realized | All types realized / \(p(n)\) |
|---|---:|---:|---:|
| \(1,2,12,15\) | 31 | 1,238 | 6,842 / 6,842 |
| \(1,2,12,16\) | 32 | 1,507 | 8,349 / 8,349 |
| \(1,2,12,21\) | 37 | 3,660 | 21,637 / 21,637 |

**Reproducible certificate.** The code below returns one cut mask per type; bit \(v\) cuts the edge from vertex \(v\) to its parent. A state records the size of the component still attached to the subtree root and the sizes of all other components. Keeping a child edge merges the two root components; cutting it closes the child component. These are exhaustive, and the components of each cut forest are connected induced blocks of the original tree.

```python
def certificate(c):
    parent = [-1]  # hub 0; label each leg from hub to tip
    for length in (1, 2, 12, c):
        start = len(parent)
        parent.extend([0, *range(start, start + length - 1)])

    D = [{(1, ()): 0} for _ in parent]
    for v in range(len(parent) - 1, 0, -1):
        u = parent[v]
        new = {}
        for (i, A), m in D[u].items():
            for (j, B), t in D[v].items():
                q = tuple(sorted(A + B))
                new.setdefault((i + j, q), m | t)
                new.setdefault((i, tuple(sorted(q + (j,)))), m | t | (1 << v))
        D[u] = new
    return {tuple(sorted(A + (i,))): m for (i, A), m in D[0].items()}

assert [len(certificate(c)) for c in (15, 16, 21)] == [6842, 8349, 21637]
```

The order-32 witness also answers Problem 4.8 negatively: a maximum-degree-4 CPET tree can have even order.
