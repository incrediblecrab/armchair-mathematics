```python
from itertools import combinations
from pysat.solvers import Minisat22

def test(t, layer):
    n = 6*t
    V = set(range(2*n))
    y = layer*n
    def name(x):
        return "uv"[x//n] + str(x % n)
    def side(x):
        return (x//n + x % n) % 2

    N = [set() for _ in V]
    for i in range(n):
        for a, b in ((i, (i+1) % n), (i, n+i), (n+i, n+(i+t) % n)):
            N[a].add(b)
            N[b].add(a)
    assert all(len(N[x]) == 3 and all(side(z) != side(x) for z in N[x]) for x in V)
    A = {x for x in V if side(x) != side(y)}
    U = (A - N[y]) | {y}
    C = V - U
    assert len(C) == n+2 and all(N[z] <= C for z in U)

    edges = {e for z in U for e in combinations(sorted(N[z]), 2)}
    colors = (1, 2, 3)
    def var(x, c):
        return 3*x+c
    clauses = [[var(x, c) for c in colors] for x in sorted(C)]
    clauses += [[-var(x, a), -var(x, b)] for x in sorted(C) for a,b in combinations(colors, 2)]
    clauses += [[-var(x, c), -var(w, c)] for x,w in sorted(edges) for c in colors]
    clauses += [[var(x, c)] for x,c in zip(sorted(N[y]), colors)]
    with Minisat22(bootstrap_with=clauses) as solver:
        sat = solver.solve()
        print(f"t={t} y={name(y)} weight={len(C)} triangles={len(U)} edges={len(edges)} SAT={sat}")
        if sat:
            model = set(solver.get_model())
            f = [next(c for c in colors if var(x,c) in model) if x in C else 0
                 for x in range(2*n)]
            assert sum(bool(a) for a in f) == n+2
            assert all({f[x] for x in N[z]} == set(colors) for z in V if not f[z])
            print("u:", ''.join(map(str, f[:n])), "v:", ''.join(map(str, f[n:])))
            return

    # Seek a directly checkable UNSAT certificate. Encode the colors by
    # 01, 10, 11: the XOR on every rainbow neighborhood must be zero.
    # A collection of such neighborhoods whose XOR is a singleton forces
    # its sole surviving colored vertex to have the forbidden color 00.
    rows = {z: sum(1 << x for x in N[z]) for z in U}
    basis = {}
    for z, row in sorted(rows.items()):
        proof = 1 << z
        while row:
            p = row.bit_length()-1
            if p not in basis:
                basis[p] = (row, proof)
                break
            b, q = basis[p]
            row ^= b
            proof ^= q

    certs = []
    for x in sorted(C):
        row, proof = 1 << x, 0
        while row and (p := row.bit_length()-1) in basis:
            b, q = basis[p]
            row ^= b
            proof ^= q
        if row == 0:
            certs.append((proof.bit_count(), x, proof))
    print("forced-zero vertices:", len(certs))
    if certs:
        _, x, proof = min(certs)
        centers = [z for z in sorted(U) if proof >> z & 1]
        odd = set()
        for z in centers:
            odd.symmetric_difference_update(N[z])
        assert odd == {x} and x in C
        print("XOR target:", name(x), "empty centers:", " ".join(map(name, centers)))
        print("center masks (u,v; bit i means index i):",
              hex(proof & ((1 << n)-1)), hex(proof >> n))

for t in (3, 9, 15):
    for layer in (0, 1):
        test(t, layer)
```
