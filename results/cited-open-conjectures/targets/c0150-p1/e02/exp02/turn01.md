```python
from collections import Counter
from functools import cache
from itertools import combinations
import networkx as nx

def rooted(g, v, parent=None):
    return tuple(sorted(rooted(g, w, v) for w in g[v] if w != parent))

branches = [()]
counts = [1]
for n in range(2, 7):
    shapes = sorted({rooted(g, v) for g in nx.nonisomorphic_trees(n) for v in g})
    branches.extend(shapes)
    counts.append(len(shapes))
assert counts == [1, 1, 2, 4, 9, 20]
triples = list(combinations(range(len(branches)), 3))
assert len(triples) == 7770

p = 2**61 - 1
q = pow(2, -1, p)
moment = [pow(1 - pow(q, k, p), -1, p) for k in range(1, 59)]

def mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i+j] += x*y
    return [v % p for v in out]

# If P(z)=z*Q(z), then F=L(P) and the message to the parent is F-P(z).
def value(Q):
    assert len(Q) <= len(moment)
    return sum(x*y for x, y in zip(Q, moment)) % p

def send(Q):
    return [value(Q)] + [(-x) % p for x in Q]

@cache
def message(tree):
    Q = [1]
    for child in tree:
        Q = mul(Q, message(child))
    return send(Q)

def sides(hub, a, b, c):
    def center(i, j, k):
        return value(mul(mul(hub[i, j], hub[j, k]), hub[k, i]))
    return center(a, b, c), center(a, c, b)

path = nx.path_graph(5)
control = tuple(branches.index(rooted(path, v)) for v in (0, 1, 2))
samples = []
control_values = []
for t in range(10):
    # G0=1 is an empty slot. At t=1 every slot has its actual branch.
    W = []
    for tree in branches:
        G = message(tree)
        W.append([(1+t*(G[0]-1)) % p] + [t*x % p for x in G[1:]]
                 if t else [1])
    hub = {}
    for i, wi in enumerate(W):
        square = mul(wi, wi)
        for j, wj in enumerate(W):
            if i != j:
                hub[i, j] = send(mul(square, wj))
    row = []
    for a, b, c in triples:
        left, right = sides(hub, a, b, c)
        row.append((left-right) % p)
    samples.append(row)
    control_values.append(sides(hub, *control))

# Nine slots give degree at most nine, so these ten evaluations suffice.
basis = []
for r in range(10):
    poly, den = [1], 1
    for s in range(10):
        if s != r:
            poly = mul(poly, [-s, 1])
            den *= r-s
    inv = pow(den, -1, p)
    basis.append([x*inv % p for x in poly])

def interpolate(values):
    return [sum(v*b[k] for v, b in zip(values, basis)) % p for k in range(10)]

hist = Counter()
full_ties, cubic_ties = [], []
full_product = cubic_product = 1
for triple, values in zip(triples, zip(*samples)):
    coeff = interpolate(values)
    assert coeff[:3] == [0, 0, 0] and sum(coeff) % p == values[1]
    hist[next((k for k, x in enumerate(coeff) if x), "none")] += 1
    if not values[1]:
        full_ties.append(triple)
    if not coeff[3]:
        cubic_ties.append(triple)
    full_product = full_product * values[1] % p
    cubic_product = cubic_product * coeff[3] % p

print("rooted counts:", counts, "pairs:", len(triples), "p:", p, "q:", q)
print("first unequal perturbation coefficient, histogram:", dict(hist))
print("cubic ties:", len(cubic_ties), "t=1 ties:", len(full_ties))
print("products of squared differences modulo p, cubic and t=1:",
      cubic_product**2 % p, full_product**2 % p)
for triple in full_ties:
    print("full tie, nested child tuples A,B,C:", tuple(branches[i] for i in triple))
cd = interpolate([(l-r) % p for l, r in control_values])
print("P5 endpoint/neighbor/middle: t=1 residues:", control_values[1],
      "cubic difference:", cd[3])

# Independent check on the 49-vertex P5 control from actual integer coloring
# counts. Pack coefficients through weight K as base-2^bits digits. Each
# count is at most binom(K+48,48) < 2^bits, so there are no digit carries.
K = 72
bits = K + 50
mask = (1 << (bits*(K+1))) - 1
digit = (1 << bits) - 1

@cache
def color_counts(tree):
    children = [color_counts(u) for u in tree]
    fixed = []
    for color in range(K+1):
        v = 1 << (bits*color)
        for total, by_color in children:
            v = (v * (total-by_color[color])) & mask
        fixed.append(v)
    return sum(fixed) & mask, fixed

A, B, C = (branches[i] for i in control)
def scaffold(a, b, c):
    return ((a, a, b), (b, b, c), (c, c, a))

l = color_counts(scaffold(A, B, C))[0]
r = color_counts(scaffold(A, C, B))[0]
witness = next(((w, (l >> (bits*w)) & digit, (r >> (bits*w)) & digit)
                for w in range(K+1) if ((l ^ r) >> (bits*w)) & digit), None)
print("P5 control: first unequal stable coefficient (weight, left, right):", witness)
```
