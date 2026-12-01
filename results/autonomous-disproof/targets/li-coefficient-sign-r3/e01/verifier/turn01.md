```python
from collections import Counter
import networkx as nx

T = nx.Graph()
T.add_node(0)
for L in (15, 12, 2, 1):
    parent = 0
    for _ in range(L):
        child = len(T)
        T.add_edge(parent, child)
        parent = child

assert nx.is_tree(T)
n = len(T)
print("vertices, edges, degree histogram:", n, T.number_of_edges(),
      dict(sorted(Counter(dict(T.degree()).values()).items())))
print("degree-4 vertices and their leaf neighbors:",
      [(v, [w for w in T[v] if T.degree(w) == 1])
       for v in T if T.degree(v) == 4])

# For each rooted subtree, count edge cuts by the size of the component
# containing the root and the sorted sizes of all other components.
def cuts(v, parent):
    states = Counter({(1, ()): 1})
    for w in T[v]:
        if w == parent:
            continue
        child = cuts(w, v)
        merged = Counter()
        for (a, A), x in states.items():
            for (b, B), y in child.items():
                closed = A + B
                merged[a + b, tuple(sorted(closed))] += x * y  # keep vw
                merged[a, tuple(sorted(closed + (b,)))] += x * y  # cut vw
        states = merged
    return states

counts = Counter()
for (a, A), multiplicity in cuts(0, None).items():
    counts[tuple(sorted(A + (a,)))] += multiplicity

def partitions(total, least=1):
    if total == 0:
        yield ()
    for k in range(least, total + 1):
        for rest in partitions(total - k, k):
            yield (k,) + rest

expected = set(partitions(n))
print("expected, realized, missing, extraneous, total cuts, min multiplicity:",
      len(expected), len(counts), len(expected - counts.keys()),
      len(counts.keys() - expected), sum(counts.values()), min(counts.values()))
assert sum(counts.values()) == 2 ** T.number_of_edges()

# Independent coefficient calculation directly from proper colorings.
# In Z[t]/(t^2), use three color weights 1+t, -1+t, -2t.
# Then e1=0, e2=-1, e3=2t and all higher elementary functions vanish.
def mul(z, w):
    return z[0] * w[0], z[0] * w[1] + z[1] * w[0]

def colorings(v, parent):
    values = [(1, 1), (-1, 1), (0, -2)]
    for w in T[v]:
        if w == parent:
            continue
        child = colorings(w, v)
        for i in range(3):
            j, k = (i + 1) % 3, (i + 2) % 3
            allowed = (child[j][0] + child[k][0], child[j][1] + child[k][1])
            values[i] = mul(values[i], allowed)
    return values

root = colorings(0, None)
constant, linear = map(sum, zip(*root))
# By homogeneity, the only surviving degree-n monomial is e3*e2^((n-3)/2).
factor = 2 * (-1) ** ((n - 3) // 2)
assert n % 2 == 1 and constant == 0 and linear % factor == 0
print("root color contributions, specialization, coefficient:",
      root, (constant, linear), linear // factor)
```
