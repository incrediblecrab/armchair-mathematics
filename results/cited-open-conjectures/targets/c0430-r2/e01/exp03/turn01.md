```python
from collections import Counter, defaultdict
from itertools import product
import networkx as nx

def search(t):
    n = 6*t
    A = [i if i % 2 == 0 else n+i for i in range(n)]
    B = [i+n if i % 2 == 0 else i for i in range(n)]
    N = ([((i-1) % n, (i+1) % n, n+i) for i in range(n)] +
         [(n+(i-t) % n, n+(i+t) % n, i) for i in range(n)])

    implications = nx.DiGraph()
    for i in range(n):
        step = 1 if i % 2 == 0 else t
        implications.add_edges_from((i, (i+s) % n) for s in (-step, step))

    def color_side(columns, empty_opposite):
        # Three nonzero two-bit colors form a rainbow triangle iff their XOR is zero.
        bit = {v: 1 << j for j, v in enumerate(columns)}
        pivots = {}
        for v in empty_opposite:
            r = sum(bit[u] for u in N[v])
            while r:
                j = r.bit_length()-1
                if j not in pivots:
                    pivots[j] = r
                    break
                r ^= pivots[j]

        basis = [1 << j for j in range(len(columns)) if j not in pivots]
        assert len(basis) == 2, (t, len(columns), len(pivots))
        for j, r in sorted(pivots.items()):
            for k, x in enumerate(basis):
                if (r & x).bit_count() % 2:
                    basis[k] |= 1 << j
        p, q = basis
        if (p | q) != (1 << len(columns))-1:
            return None
        return {v: int(bool(p & b)) + 2*int(bool(q & b)) for v, b in bit.items()}

    summary = Counter()
    exceptional = defaultdict(list)
    total_mixed = total_valid = 0

    for d in range(1, n//2+1):
        H = implications.copy()
        H.remove_nodes_from([0, d])
        C = nx.condensation(H)
        order = list(reversed(list(nx.topological_sort(C))))
        pos = {c: j for j, c in enumerate(order)}
        sizes = [len(C.nodes[c]["members"]) for c in order]
        edges = [(pos[x], pos[y]) for x, y in C.edges()]
        intact = sorted(H)
        comp = {i: pos[C.graph["mapping"][i]] for i in intact}

        def monotone_labels():
            succ = [[] for _ in order]
            for x, y in edges:
                assert y < x
                succ[x].append(y)
            b = [0]*len(order)
            def visit(j):
                if j == len(b):
                    yield tuple(b)
                    return
                b[j] = 0
                yield from visit(j+1)
                if all(b[y] for y in succ[j]):
                    b[j] = 1
                    yield from visit(j+1)
            yield from visit(0)

        supports = mixed = valid = max_minority = 0
        for b in monotone_labels():
            supports += 1
            ones = sum(s*x for s, x in zip(sizes, b))
            minority = min(ones, n-2-ones)
            max_minority = max(max_minority, minority)
            if minority < 2:
                continue
            mixed += 1
            E = {A[i] if b[comp[i]] else B[i] for i in intact}
            assert len(E) == n-2 and all(E.isdisjoint(N[v]) for v in E)
            ca = color_side([v for v in A if v not in E], E.intersection(B))
            cb = color_side([v for v in B if v not in E], E.intersection(A))
            if ca is None or cb is None:
                continue

            colors = ca | cb
            f = [colors.get(v, 0) for v in range(2*n)]
            assert {v for v, c in enumerate(f) if not c} == E
            assert sum(bool(c) for c in f) == n+2
            assert all({f[u] for u in N[v]} == {1, 2, 3} for v in E)
            if total_valid + valid == 0:
                print("CERTIFICATE t,d,weight,checked_empty =", t, d, n+2, len(E))
                print("u[0..6t-1] =", "".join(map(str, f[:n])))
                print("v[0..6t-1] =", "".join(map(str, f[n:])), flush=True)
            valid += 1

        key = (tuple(sorted(sizes)), supports, max_minority, mixed, valid)
        summary[key] += 1
        if len(sizes) > 1:
            exceptional[key].append(d)
        total_mixed += mixed
        total_valid += valid

    print(f"t={t}: {n//2} separations, {total_mixed} qualifying supports, "
          f"{total_valid} colorable qualifying supports")
    for key, count in sorted(summary.items()):
        print("  (SCC sizes, labelings, max minority, qualifying, colorable) =",
              key, "separations =", count,
              "d =" + str(exceptional[key]) if key in exceptional else "")
    print(flush=True)

for t in (57, 63, 69):
    search(t)
```
