```python
from itertools import combinations
from pysat.solvers import Glucose4

def test(t, layer):
    n = 6*t
    def neighbors(z):
        i = z % n
        if z < n:
            return ((i-1) % n, (i+1) % n, n+i)
        return (i, n+(i-t) % n, n+(i+t) % n)

    # A[i] and B[i] are the two endpoints of spoke i, with A[0] the hole.
    A = [i + n*(layer ^ (i % 2)) for i in range(n)]
    B = [i + n*(1 ^ layer ^ (i % 2)) for i in range(n)]
    x = A[0]
    exempt = set(neighbors(x))
    rows = {}
    for i, y in enumerate(B):
        if y not in exempt:
            tri = tuple(z % n for z in neighbors(y))
            assert 0 not in tri and len(set(tri)) == 3
            assert tuple(A[j] for j in tri) == neighbors(y)
            rows[i] = tri
    assert len(rows) == n-3

    edges = {tuple(sorted(e)) for tri in rows.values() for e in combinations(tri, 2)}
    colors = (1, 2, 3)
    def var(j, c):
        return 3*(j-1) + c

    with Glucose4() as sat:
        for j in range(1, n):
            sat.add_clause([var(j, c) for c in colors])
            for a, b in combinations(colors, 2):
                sat.add_clause([-var(j, a), -var(j, b)])
        for j, k in sorted(edges):
            for c in colors:
                sat.add_clause([-var(j, c), -var(k, c)])
        for j, c in zip(next(iter(rows.values())), colors):
            sat.add_clause([var(j, c)])
        feasible = sat.solve()
        model = {lit for lit in sat.get_model() if lit > 0} if feasible else set()

    name = lambda z: ("u" if z < n else "v") + str(z % n)
    print(f"t={t} x={name(x)} vertices={n-1} triangles={len(rows)} "
          f"edges={len(edges)} {'SAT' if feasible else 'UNSAT'}", flush=True)

    if feasible:
        f = [0]*(2*n)
        for j in range(1, n):
            (f[A[j]],) = [c for c in colors if var(j, c) in model]
        for z, c in zip(sorted(exempt), colors):
            f[z] = c
        u, v = f[:n], f[n:]
        weight = sum(bool(c) for c in f)
        bad = [i for i in range(n) if not u[i]
               and {u[(i-1)%n], v[i], u[(i+1)%n]} != set(colors)]
        bad += [n+i for i in range(n) if not v[i]
                and {v[(i-t)%n], u[i], v[(i+t)%n]} != set(colors)]
        assert weight == n+2 and not bad
        print("weight", weight, "empty vertices checked", 2*n-weight, "violations", len(bad))
        print("u[0:] =", "".join(map(str, u)))
        print("v[0:] =", "".join(map(str, v)))
        return

    # Seek an independently checkable UNSAT certificate: a collection of
    # required rainbow triples whose symmetric difference is a singleton.
    # Encoding colors as 01,10,11, every such triple must have XOR zero.
    masks = {i: sum(1 << j for j in tri) for i, tri in rows.items()}
    pivots = {}
    def reduce_row(mask, witness):
        while mask:
            p = mask.bit_length()-1
            if p not in pivots:
                break
            a, b = pivots[p]
            mask ^= a
            witness ^= b
        return mask, witness

    for i, mask in masks.items():
        a, b = reduce_row(mask, 1 << i)
        if a:
            pivots[a.bit_length()-1] = (a, b)

    forced = []
    for j in range(1, n):
        a, b = reduce_row(1 << j, 0)
        if not a:
            forced.append((b.bit_count(), j, b))
    print("binary rank", len(pivots), "forced-zero colored vertices", len(forced))
    if forced:
        size, j, b = min(forced)
        chosen = [i for i in rows if (b >> i) & 1]
        parity = set()
        for i in chosen:
            parity.symmetric_difference_update(neighbors(B[i]))
        assert parity == {A[j]} and len(chosen) == size
        print(f"XOR certificate: singleton={name(A[j])} row_count={size} "
              f"mask={b:#x} (bit i selects N(B[i]))", flush=True)

for t in (57, 63, 81):
    for layer in (0, 1):
        test(t, layer)
```
