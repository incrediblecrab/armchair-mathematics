```python
from collections import Counter, defaultdict
from itertools import permutations, product
import numpy as np

nodes, sizes, ids = [], [], {}
def node(children):
    key = tuple(sorted(children))
    if key not in ids:
        ids[key] = len(nodes)
        nodes.append(key)
        sizes.append(1 + sum(sizes[c] for c in key))
    return ids[key]

leaf = node(())
arm2 = node((leaf,))
arm3 = node((arm2,))
extensions = [x for x in product(range(4), repeat=4) if sum(x) <= 3]
records = defaultdict(list)
raw, canonical = Counter(), Counter()

for side, degrees in enumerate(((3, 6, 7, 10), (4, 4, 9, 9))):
    for shape, edges, root in (
        ("path", ((0, 1), (1, 2), (2, 3)), 1),
        ("claw", ((0, 1), (0, 2), (0, 3)), 0),
    ):
        for d in sorted(set(permutations(degrees))):
            arms = tuple(d[i] - sum(i in e for e in edges) for i in range(4))
            assert min(arms) >= 0 and sum(arms) == 20
            for lens in product((2, 3, 4), repeat=3):
                adj = [[] for _ in range(4)]
                for (i, j), length in zip(edges, lens):
                    adj[i].append((j, length))
                    adj[j].append((i, length))
                for x in extensions:
                    if any(a < b for a, b in zip(arms, x)):
                        continue
                    raw[side, shape] += 1
                    if shape == "path":
                        if (d, lens, x) > (d[::-1], lens[::-1], x[::-1]):
                            continue
                    else:
                        rays = list(zip(d[1:], lens, x[1:]))
                        if rays != sorted(rays):
                            continue

                    def build(i, parent):
                        children = [arm2] * (arms[i] - x[i]) + [arm3] * x[i]
                        for j, length in adj[i]:
                            if j != parent:
                                c = build(j, i)
                                for _ in range(length - 1):
                                    c = node((c,))
                                children.append(c)
                        return node(children)

                    v = build(root, -1)
                    n = 41 + sum(lens) + sum(x)
                    assert sizes[v] == n
                    records[n, side].append((v, (shape, d, lens, x)))
                    canonical[side, shape] += 1

# F_T(z) = S_T - B_T(z), B_T(z) = z prod F_child(z).
# Summing z^j over all root colors gives (1-q^j)^(-1).
def modular(p, q):
    assert (max(sizes) + 1) * (p - 1)**2 < 2**63
    pj = np.array([pow(1 - pow(q, j, p), -1, p)
                   for j in range(1, max(sizes) + 1)], dtype=np.int64)
    F, values = [], []
    for children in nodes:
        a = np.array([1], dtype=np.int64)
        for c in children:
            a = np.convolve(a, F[c]) % p
        s = int(a @ pj[:len(a)]) % p
        f = np.empty(len(a) + 1, dtype=np.int64)
        f[0], f[1:] = s, (-a) % p
        F.append(f)
        values.append(s)
    assert values[arm2] == (int(pj[0])**2 - int(pj[1])) % p
    return values

s1 = modular(7340033, 3)
s2 = modular(167772161, 243)

# layer[k] = 60^k sum_{|A|=k} 1/prod_C |C|, exactly for k <= 4.
# Before closing the root component its divisor is omitted; j is its size minus one.
layers, factors = [], []
for children in nodes:
    a = {(0, 0): 1}
    for c in children:
        b = defaultdict(int)
        for (k, j), u in a.items():
            for (l, i), w in factors[c].items():
                if k + l <= 4:
                    b[k + l, j + i] += u * w
        a = b
    closed = [0] * 5
    for (k, j), u in a.items():
        assert u % (j + 1) == 0
        closed[k] += u // (j + 1)
    layers.append(tuple(closed))
    factor = {(k, 0): u for k, u in enumerate(closed) if u}
    factor.update({(k + 1, j + 1): 60 * u for (k, j), u in a.items() if k < 4})
    factors.append(factor)

print("side,shape -> valid descriptions; isomorphism classes")
for key in sorted(raw):
    print(key, raw[key], canonical[key])
print("n  classes_A  classes_B  cross_pairs  layer4_ties  mod1_ties  mod1_and_mod2_ties")
totals = [0] * 6
example = None
for n in range(47, 57):
    A, B = records[n, 0], records[n, 1]
    assert len({layers[v][:4] for v, _ in A + B}) == 1
    def pairs(key):
        a = Counter(key(v) for v, _ in A)
        b = Counter(key(v) for v, _ in B)
        return sum(m * b[k] for k, m in a.items())
    joint = lambda v: (s1[v], s2[v])
    row = (len(A), len(B), len(A)*len(B), pairs(lambda v: layers[v][4]),
           pairs(lambda v: s1[v]), pairs(joint))
    totals = [a + b for a, b in zip(totals, row)]
    print(n, *row)
    if row[-1]:
        targets = {joint(v) for v, _ in B} & {joint(v) for v, _ in A}
        for group in (A, B):
            print("joint survivors:", [(d, joint(v)) for v, d in group if joint(v) in targets])
    if row[3] and example is None:
        by_layer = {layers[v][4]: (v, d) for v, d in A}
        for w, e in B:
            k = layers[w][4]
            if k in by_layer:
                v, d = by_layer[k]
                example = (n, k, d, joint(v), e, joint(w))
                break
print("TOTAL", *totals)
print("First fourth-layer tie (n, scaled layer, A, signature A, B, signature B):", example)
```
