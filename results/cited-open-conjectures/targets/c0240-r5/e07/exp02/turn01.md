```python
from collections import Counter
from itertools import combinations
import networkx as nx

N = 33
ALL = (1 << N) - 1
V = (0, 11, 22)

def rot(m, t):
    return ((m << t) & ALL) | (m >> (N - t))

def point(x, y):
    return (x + 11 * ((x - y) % 3)) % N

def target(a, b, i, j):
    fibres = [(0, range(3)), (1, [0]),
              (a, [y for y in range(3) if y != i]),
              (b, [y for y in range(3) if y != j])]
    return sum(1 << point(x, y) for x, ys in fibres for y in ys)

def signatures(D):
    lookup = {}
    for t in range(N):
        m = rot(D, t)
        x = m
        while True:
            lookup[x] = lookup.get(x, 0) | (1 << t)
            if not x:
                break
            x = (x - 1) & m
    w = Counter(lookup.values())
    assert sum(R.bit_count() * n for R, n in w.items()) == 33 * 256
    return lookup, w

def orbit_optimum(w):
    g = nx.Graph()
    orbit = {}
    for R in w:
        O = {rot(R, v) for v in V}
        if R == min(O) and all(R & Q for Q in O):
            orbit[R] = O
            g.add_node(R, weight=sum(w[Q] for Q in O))
    for R, Q in combinations(orbit, 2):
        if all(R & T for T in orbit[Q]):
            g.add_edge(R, Q)

    # Every two subsets of a 3-set of size >= 2 meet.
    vmask = sum(1 << v for v in V)
    best = [R for R in orbit if (R & vmask).bit_count() >= 2]
    value = sum(g.nodes[R]["weight"] for R in best)
    assert value == 80
    # Pin a minimum-cardinality orbit. Horizontal translation makes its
    # representative the smallest of all 33 translates without loss.
    for R in orbit:
        if any(rot(R, t) < R for t in range(1, N)):
            continue
        r = R.bit_count()
        compatible = [Q for Q in g[R] if Q.bit_count() >= r]
        base = g.nodes[R]["weight"]
        if base + sum(g.nodes[Q]["weight"] for Q in compatible) <= value:
            continue
        ext, z = nx.max_weight_clique(g.subgraph(compatible), weight="weight")
        if base + z > value:
            best, value = [R] + ext, base + z
    return value, {Q for R in best for Q in orbit[R]}, len(g)

def certificate(key, D, lookup, selected, value):
    xs = sorted((x for x, R in lookup.items() if R in selected),
                key=int.bit_count, reverse=True)
    maximal = []
    for x in xs:
        if not any((x & m) == x for m in maximal):
            maximal.append(x)
    rebuilt = {0}
    for m in maximal:
        x = m
        while x:
            rebuilt.add(x)
            x = (x - 1) & m
    shifts = [[min(t for t in range(N) if ((x | y) & ~rot(D, t)) == 0)
               for y in maximal[:k+1]] for k, x in enumerate(maximal)]
    assert len(rebuilt) >= value and len(rebuilt) > 256
    print("CERTIFICATE:", key, "D mask", D, "maximal omission masks", maximal,
          "lower triangular covering shifts", shifts, "size", len(rebuilt), flush=True)

tail_patterns = Counter()
orbit_values = Counter()
tail_max = pool_max = None
surviving_pins = []
orbit_example = None
largest_graph = classes = 0

# Normalize the unique full and singleton fibres to x=0,1 and the
# singleton phase to 0. Only simultaneous phase negation remains.
for a, b in combinations(range(2, 11), 2):
    for i, j in [(0, 0), (0, 1), (1, 0), (1, 1), (1, 2)]:
        key = (a, b, i, j)
        D = target(*key)
        lookup, w = signatures(D)
        h = Counter()
        for R, n in w.items():
            if R & 1:
                h[R.bit_count()] += n
        assert sum(h.values()) == 256
        passed = []
        for r in sorted(h):
            if r < 3:
                continue
            tail = sum(n for k, n in h.items() if k >= r)
            entry = (r * tail, key, r, tail)
            if tail_max is None or entry > tail_max:
                tail_max = entry
            if r * tail <= 256:
                continue
            passed.append(r)
            eligible = [(Q, n) for Q, n in w.items() if Q.bit_count() >= r]
            pins = {min(rot(R, t) for t in range(N))
                    for R in w if R & 1 and R.bit_count() == r}
            for R in pins:
                pool = sum(n for Q, n in eligible if Q & R)
                entry = (pool, key, r, R)
                if pool_max is None or entry > pool_max:
                    pool_max = entry
                if pool > 256:
                    surviving_pins.append(entry)
        tail_patterns[tuple(passed)] += 1
        z, selected, nv = orbit_optimum(w)
        orbit_values[z] += 1
        largest_graph = max(largest_graph, nv)
        if orbit_example is None or z > orbit_example[0]:
            orbit_example = (z, key, sorted(selected))
        if z > 256:
            certificate(key, D, lookup, selected, z)
            raise SystemExit
        classes += 1

print("affine classes:", classes, "labelled targets:", 11*10*36*27)
print("unrestricted: passing minimum witness counts -> classes:", dict(tail_patterns))
print("largest r * star-tail count (value, target, r, tail):", tail_max)
print("largest pinned pool among tail survivors:", pool_max)
print("pins still above 256:", len(surviving_pins),
      "in classes:", len({p[1] for p in surviving_pins}),
      "top 10:", sorted(surviving_pins, reverse=True)[:10])
print("exact vertical-invariant optimum -> classes:", sorted(orbit_values.items()))
print("largest orbit graph:", largest_graph, "vertices")
print("best vertical example (size, target, signature masks):", orbit_example)
```
