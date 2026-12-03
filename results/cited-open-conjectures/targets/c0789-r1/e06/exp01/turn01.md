```python
from collections import Counter
from itertools import combinations

V = tuple(range(16))
E = tuple(combinations(V, 2))
idx = {e: i for i, e in enumerate(E)}
# Vertex 8*b+x; x is in the polynomial basis modulo z^3+z+1.
def square(x):
    y = sum(((x >> i) & 1) << (2*i) for i in range(3))
    for j in (4, 3):
        if y >> j & 1:
            y ^= 0b1011 << (j-3)
    return y

sigma = tuple((v & 8) | square(v & 7) for v in V)
T = [tuple(v ^ a for v in V) for a in range(8)]
fixed = frozenset(v for v in V if sigma[v] == v)
assert fixed == {0, 1, 8, 9}

def edge_action(p):
    return tuple(idx[tuple(sorted((p[u], p[v])))] for u, v in E)

def move(F, perm):
    return frozenset(perm[i] for i in F)

tr = list(map(edge_action, T))
fr = edge_action(sigma)

def edge_orbits(domain, generators):
    left = set(domain)
    out = []
    while left:
        orb = {min(left)}
        while True:
            new = orb.union(*(move(orb, g) for g in generators))
            if new == orb:
                break
            orb = new
        out.append(frozenset(orb))
        left -= orb
    return out

def invariant_two_factors(vertices, generators):
    vertices = frozenset(vertices)
    domain = [i for i, (u, v) in enumerate(E) if u in vertices and v in vertices]
    orbs = edge_orbits(domain, generators)
    def visit(j, F, deg):
        if j == len(orbs):
            if all(deg[v] == 2 for v in vertices):
                yield F
            return
        yield from visit(j+1, F, deg)
        d = deg.copy()
        for i in orbs[j]:
            u, v = E[i]
            d[u] += 1
            d[v] += 1
        if max(d) <= 2:
            yield from visit(j+1, F | orbs[j], d)
    return list(visit(0, frozenset(), [0]*16))

global_fixed = invariant_two_factors(V, [tr[1], tr[2], tr[4], fr])
print("T- and Frobenius-fixed factors:", len(global_fixed))
print("neighbor pairs at vertex 0:",
      sorted(tuple(v for v in V[1:] if idx[0,v] in F) for F in global_fixed))

# At a sigma-fixed vertex the order-3 permutation acts trivially on
# its two neighbors. Thus no seed edge crosses this partition.
gens = [tr[1], fr]
inside = invariant_two_factors(fixed, gens)
outside = invariant_two_factors(set(V)-fixed, gens)
print("independent invariant 2-factors on the fixed four and remaining twelve:",
      len(inside), len(outside))

hist = Counter()
survivors = []
for I in inside:
    for O in outside:
        F = I | O
        translates = frozenset(move(F, g) for g in tr)
        cross_degree = sum((E[i][0] >> 3) != (E[i][1] >> 3) for i in O) // 6
        # The three nonidentity cosets modulo <1> are cycled by sigma.
        overlaps = tuple(len(F & move(F, tr[t])) for t in (2, 4, 6))
        assert len(set(overlaps)) == 1
        hist[cross_degree, len(translates), overlaps[0]] += 1
        if len(translates) == 4 and all(len(A & B) == 2
                                       for A, B in combinations(translates, 2)):
            survivors.append(F)

print("(outside cross-degree, T-orbit size, overlap with translate by 2): seed count")
for key, n in sorted(hist.items()):
    print(key, n)
print("size-4 seeds passing all distinct translate intersections:", len(survivors))
if survivors:
    for D in global_fixed:
        ok = [F for F in survivors if len(D & F) == 2]
        print("compatible seeds for fixed factor", sorted(D), ":", [sorted(F) for F in ok])
```
