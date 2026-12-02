```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations
import networkx as nx

# a_i=i, b_i=3+i, w=6. The bridge is wx, x=7.
# The last two edges represent the other two edges at x.
F = [(0, 6), (3, 6)] + [(a, b) for a in range(3) for b in range(3, 6)
                          if (a, b) != (0, 3)]
E = F + [(6, 7), (7, 8), (7, 9)]
L = nx.Graph()
L.add_nodes_from(range(len(E)))
L.add_edges_from((i, k) for i, k in combinations(range(len(E)), 2)
                 if set(E[i]) & set(E[k]))
D = dict(nx.all_pairs_shortest_path_length(L))
print("Internal edge order:", F)
print("Internal pair distances:", sorted(Counter(
    D[i][k] for i, k in combinations(range(10), 2)).items()))
for k in range(10, 13):
    print("Internal edges at distance <=2 from", E[k],
          [F[i] for i in range(10) if D[i][k] <= 2])

full = (1 << 10) - 1
packs = {}
cap = {}
for r in (1, 2):
    packs[r] = [m for m in range(full + 1)
                if all(D[i][k] > r for i, k in combinations(
                    (i for i in range(10) if m >> i & 1), 2))]
    cap[r] = max(m.bit_count() for m in packs[r])
print("Internal capacities (ordinary, induced):", cap[1], cap[2])

def mask(edges):
    return sum(1 << F.index(e) for e in edges)

# Two proposed templates, indexed by whether the bridge is ordinary.
ordinary_bridge = [mask([(a, 3 + (a + s) % 3) for a in range(3)])
                   for s in (1, 2)]
induced_bridge = [mask([(0, 6), (1, 3), (2, 4)]),
                  mask([(3, 6), (0, 4), (1, 5)])]
deep = mask([(1, 4)])  # a_1 b_1

def extensions(j, h, boundary, template):
    radii = [1] * j + [2] * h
    assert sum(cap[r] for r in radii) == len(F)
    # Equality forces every class to attain its internal capacity.
    options = []
    for c, r in enumerate(radii):
        forbidden = sum(1 << i for i in range(10)
                        if any(c == b and D[i][10 + k] <= r
                               for k, b in enumerate(boundary)))
        opts = [m for m in packs[r] if m.bit_count() == cap[r]
                and not (m & forbidden)]
        if template and c < j:
            prescribed = ordinary_bridge if boundary[0] < j else induced_bridge
            opts = [m for m in opts if m == prescribed[c]]
        if template and c == boundary[0] and c >= j:
            opts = [m for m in opts if m == deep]
        options.append(opts)

    @cache
    def count(c, left):
        if c == len(options):
            return int(left == 0)
        return sum(count(c + 1, left ^ m) for m in options[c] if m & left == m)

    total = count(0, full)
    witness = None
    if total and template:
        left = full
        colors = [-1] * 10 + list(boundary)
        for c, opts in enumerate(options):
            m = next(m for m in opts if m & left == m and count(c + 1, left ^ m))
            for i in range(10):
                if m >> i & 1:
                    colors[i] = c
            left ^= m
        # Independently check the endpoint formulation, including the boundary.
        assert -1 not in colors
        for c, r in enumerate(radii):
            cls = [e for e, v in zip(E, colors) if v == c]
            ends = {v for e in cls for v in e}
            assert len(ends) == 2 * len(cls)
            if r == 2:
                assert {e for e in E if set(e) <= ends} == set(cls)
        witness = ''.join(map(str, colors[:10]))
    count.cache_clear()
    return total, witness

for j, h in [(2, 4), (1, 7)]:
    rows = defaultdict(Counter)
    examples = {}
    covered = fixed_covered = 0
    for b in permutations(range(j + h), 3):
        ways, _ = extensions(j, h, b, False)
        fixed, witness = extensions(j, h, b, True)
        assert fixed <= ways
        covered += int(ways > 0)
        fixed_covered += int(fixed > 0)
        key = ("ordinary" if b[0] < j else "induced", sum(c < j for c in b[1:]))
        rows[key][ways, fixed] += 1
        examples.setdefault(key, (b, witness))
    print("\nPalette", (j, h), "extendible signatures:", covered,
          "extendible by fixed templates:", fixed_covered)
    print("Bridge, #ordinary stubs | (all extensions, template extensions): "
          "signature count | example (boundary, internal coloring)")
    for key in sorted(rows):
        print(key, dict(rows[key]), examples[key])
```
