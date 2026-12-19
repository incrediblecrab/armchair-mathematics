```python
from itertools import combinations, permutations
from collections import Counter, defaultdict

# Petersen bags are the two-subsets of {0,...,4}; disjoint bags are adjacent.
V = list(combinations(range(5), 2))
n = len(V)
U = (1 << n) - 1
N = [sum(1 << j for j, b in enumerate(V) if set(a).isdisjoint(b)) for a in V]
D = [m | (1 << i) for i, m in enumerate(N)]

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

triples = [t for t in combinations(range(n), 3) if D[t[0]] | D[t[1]] | D[t[2]] == U]
partners = [0] * n
for t in triples:
    for i, j in permutations(t, 2):
        partners[i] |= 1 << j
assert all(any(i in t for t in triples) for i in range(n))

# For every pair of nonempty supports S,T for ports 1,2, look for:
# A: a dominating triple with distinct designated bags in S and T; or
# B: one bag dominating S union T, itself extendible to a dominating triple.
# All ports in a bag have the same closed neighborhood within the layer.
local = Counter()
weighted = Counter()
uncovered = []
for S in range(1, U + 1):
    compatible = 0
    for i in bits(S):
        compatible |= partners[i]
    for T in range(1, U + 1):
        if compatible & T:
            kind = "A"
        elif any(not ((S | T) & ~d) for d in D):
            kind = "B_only"
        else:
            kind = "neither"
            if len(uncovered) < 3:
                uncovered.append((S, T))
        local[kind] += 1
        # Port 0 is forced outside S union T and optional inside.
        weighted[kind] += 1 << (S | T).bit_count()

assert sum(weighted.values()) == 7**10 - 2*3**10 + 1
print("dominating triples:", triples)
print("support pairs:", dict(local), "seven-mask layer counts:", dict(weighted))
print("ordered labelled two-layer patterns:", sum(weighted.values())**2, "uncovered examples:", uncovered)

# Exact path screen on the full singleton {1},{2} subfamily, up to independent
# relabellings of the five symbols in each layer and interchange of layers.
idx = {a: i for i, a in enumerate(V)}
perms = [[idx[tuple(sorted((p[a], p[b])))] for a, b in V] for p in permutations(range(5))]
orbits = {}
seen = set()
for s in range(1, U):
    if s not in seen:
        orb = {sum(1 << p[i] for i in bits(s)) for p in perms}
        seen.update(orb)
        orbits[s] = len(orb)
assert sum(orbits.values()) == 1022

def graph(s, t):
    return ([N[i] | ((t if s >> i & 1 else U ^ t) << n) for i in range(n)] +
            [(N[i] << n) | (s if t >> i & 1 else U ^ s) for i in range(n)])

def has_path(g, k):
    full = (1 << len(g)) - 1
    def dfs(v, allowed, left):
        options = g[v] & allowed
        if left == 1:
            return bool(options)
        if not options:
            return False
        rest = allowed & ~g[v] & ~(1 << v)
        return any(dfs(w, rest, left - 1) for w in bits(options))
    return any(dfs(v, full ^ (1 << v), k - 1) for v in range(len(g)))

print("single Petersen P5/P6/P7:", [has_path(N, k) for k in (5, 6, 7)])
classes, labelled, examples = Counter(), Counter(), defaultdict(list)
for s in orbits:
    for t in orbits:
        if t < s:
            continue
        g = graph(s, t)
        typ = "P6-free" if not has_path(g, 6) else ("P7-free only" if not has_path(g, 7) else "contains P7")
        classes[typ] += 1
        labelled[typ] += (1 + (s != t)) * orbits[s] * orbits[t]
        if len(examples[typ]) < 5:
            examples[typ].append((s, t))
assert sum(labelled.values()) == 1022**2
print("binary singleton path screen, orbit pairs:", dict(classes))
print("ordered labelled counts:", dict(labelled), "example port-1 support masks:", dict(examples))
```
