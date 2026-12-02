```python
from functools import cache
from itertools import combinations, permutations
from collections import Counter
import networkx as nx
import numpy as np

P = 998244353
A = ((0,1,2), (0,3,4), (1,3,5), (2,4,5))
B = ((0,1,3), (0,2,4), (1,2,5), (3,4,5))

def relabel(side, labels):
    return tuple(sorted(tuple(sorted(labels[i] for i in triple)) for triple in side))

local = Counter(tuple(sorted((relabel(A, s), relabel(B, s))))
                for s in permutations(range(6)))
assert len(local) == 15 and set(local.values()) == {48}

def rooted(g, v, parent=None):
    return tuple(sorted(rooted(g, w, v) for w in g[v] if w != parent))

def code(t):
    return "(" + "".join(map(code, t)) + ")"

types = sorted({rooted(g, v) for g in nx.nonisomorphic_trees(5) for v in g})
assert len(types) == 9
pairs = [(relabel(a, s), relabel(b, s))
         for s in combinations(range(9), 6) for a, b in sorted(local)]
sides = sorted({side for pair in pairs for side in pair})
assert len(pairs) == 1260 and len(sides) == 2520
print("Rooted types (zero-based; parentheses enclose the children):",
      [code(t) for t in types])

# Check the marked-slot incidence underlying the proposed cancellation.
def incidence(side, k):
    slots = [(b, i) for b, triple in enumerate(side) for i in triple]
    return Counter(tuple(sorted(tuple(sorted(i for b, i in marked if b == j))
                                for j in range(4)))
                   for marked in combinations(slots, k))

print("Marked-slot incidence tables equal, k=0,1,2,3:",
      [incidence(A, k) == incidence(B, k) for k in range(4)])

def zprod(polys):
    v = np.array([0, 1], dtype=object)
    for f in polys:
        v = np.convolve(v, f) % P
    return v

# Row k is the coefficient of y^k, where y marks a source (strict local
# minimum of the coloring). Discarding degrees >=4 never affects these rows.
def marked_zprod(polys):
    v = np.zeros((4, 2), dtype=object)
    v[0, 1] = 1
    for f in polys:
        w = np.zeros((4, v.shape[1] + f.shape[1] - 1), dtype=object)
        for k in range(4):
            for j in range(k + 1):
                w[k] += np.convolve(v[j], f[k-j])
        v = w % P
    return v

def experiment(q):
    powers = [pow(q, j, P) for j in range(66)]
    assert 1 not in powers[1:]
    inv = np.array([0] + [pow(1-x, -1, P) for x in powers[1:]], dtype=object)
    upper = np.array(powers, dtype=object) * inv % P

    def L(f):
        return f @ inv[:f.shape[-1]] % P

    def forbid(b):
        assert b[0] == 0
        f = (-b) % P
        f[0] = L(b)
        return f

    @cache
    def limb(t):
        return forbid(zprod(limb(child) for child in t))

    @cache
    def binmsg(triple):
        return forbid(zprod(limb(types[i]) for i in triple))

    # G: parent smaller than root, so root cannot be a source.
    # H: parent larger or absent; mark root iff all children are larger.
    def rooted_weights(children):
        G = marked_zprod(f for f, u in children)
        all_larger = marked_zprod(u for f, u in children)
        H = G - all_larger
        H[1:] += all_larger[:-1]
        return G, H % P

    def parent_messages(children):
        G, H = rooted_weights(children)
        n = G.shape[1]
        U = G * upper[:n] % P   # sum over child colors d > parent color c
        F = (U - H * inv[:n]) % P
        F[:, 0] = L(H)          # adds the constant in the sum over d < c
        return F, U

    @cache
    def marked_limb(t):
        return parent_messages([marked_limb(child) for child in t])

    @cache
    def marked_bin(triple):
        return parent_messages([marked_limb(types[i]) for i in triple])

    vals = {}
    for side in sides:
        b = zprod(binmsg(triple) for triple in side)
        _, H = rooted_weights([marked_bin(triple) for triple in side])
        layers = tuple(map(int, L(H)))
        assert b.size == 66 and layers[0] == 0
        vals[side] = (int(L(b)), *layers[1:])

    ties, delta = [0]*4, [1]*4
    for a, b in pairs:
        for j, (v, w) in enumerate(zip(vals[a], vals[b])):
            d = (v-w) % P
            ties[j] += (d == 0)
            delta[j] = delta[j] * d*d % P
    print("q =", q, "columns = (full, one source, two sources, three sources)")
    print("  tied pairs:", ties, "products of squared differences:", delta)
    print("  assignment types 0..5 in label order; A:", vals[A], "B:", vals[B])
    return {pair for pair in pairs if vals[pair[0]][0] == vals[pair[1]][0]}

survivors = experiment(3) & experiment(243)
print("Full two-point survivors:", len(survivors), sorted(survivors)[:20])
```
