```python
from itertools import combinations, permutations
from collections import Counter
from pysat.solvers import Minisat22

# A twisted strip unrolls the transfer at its actual row-shifted boundary.
# An untwisted strip is used only as a possible repeatable insertion.
def solve(m, loop=0, budget=400000):
    q = 4
    clauses = []
    nv = 0

    def cell():
        nonlocal nv
        x = tuple(range(nv + 1, nv + q + 1))
        nv += q
        clauses.append(list(x))
        clauses.extend([-a, -b] for a, b in combinations(x, 2))
        return x

    def strip(n, twist):
        U, V = [[[cell() for r in range(5)] for j in range(n)]
                for _ in range(2)]

        def outer(j, r):
            t, j = divmod(j, n)
            return U[j][(r + t * twist) % 5]

        def edge(x, y):
            clauses.extend([-a, -b] for a, b in zip(x, y))

        def exactly_two(a, b, c):
            clauses.extend([-a[h], -b[h], -c[h]] for h in range(q))
            clauses.extend([-a[h], -b[k], -c[l]]
                           for h, k, l in permutations(range(q), 3))

        for j in range(n):
            for r in range(5):
                x, y = U[j][r], V[j][r]
                left, right = outer(j - 1, r), outer(j + 1, r)
                lo, hi = V[j][(r - 2) % 5], V[j][(r + 2) % 5]
                edge(x, right)
                edge(x, y)
                edge(y, hi)
                exactly_two(left, right, y)
                exactly_two(lo, hi, x)
        return U, V

    base = strip(m, 1)
    clauses += [[base[0][0][0][0]], [base[1][0][0][1]]]
    strips = [base]
    if loop:
        insert = strip(loop, 0)
        strips.append(insert)
        # Match the ordered outer columns 0,1. Splice at the edge 0 -> 1.
        for j in (0, 1):
            for r in range(5):
                for a, b in zip(base[0][j][r], insert[0][j][r]):
                    clauses.extend(([-a, b], [a, -b]))

    with Minisat22(bootstrap_with=clauses) as s:
        s.conf_budget(budget)
        ans = s.solve_limited()
        print("m", m, "insertion length", loop, "SAT", ans,
              "conflicts", s.accum_stats()["conflicts"], flush=True)
        if ans is not True:
            return ans, []
        positive = {a for a in s.get_model() if a > 0}
    def decode(layer):
        return [tuple(next(h for h, a in enumerate(x) if a in positive)
                      for x in col) for col in layer]
    return True, [(decode(U), decode(V)) for U, V in strips]

# Independent certificate check in the original GP vertex indexing.
def verify(U, V):
    m = len(U)
    n = 5 * m
    u, v = [[layer[j][r] for r in range(5) for j in range(m)]
            for layer in (U, V)]
    hist = Counter()
    for i in range(n):
        for x, neighbors in (
            (u[i], (u[i-1], u[(i+1) % n], v[i])),
            (v[i], (v[(i-2*m) % n], v[(i+2*m) % n], u[i]))
        ):
            assert x not in neighbors
            hist[len(set(neighbors))] += 1
    assert hist == {2: 2*n}
    print("verified m", m, "palette", sorted(set(u+v)),
          "neighborhood histogram", dict(hist), flush=True)

def show(label, strip):
    print(label, "U,V as columns, each in row order 0..4:")
    for layer in strip:
        print(" ".join("".join(map(str, col)) for col in layer), flush=True)

for m in (5, 15, 25):
    U = [tuple((r + 2*j) % 5 for r in range(5)) for j in range(m)]
    V = [tuple((x + (2 if j else -2)) % 5 for x in col)
         for j, col in enumerate(U)]
    verify(U, V)

ans, direct = solve(5)
if direct:
    show("direct m=5", direct[0])
    verify(*direct[0])
    for ell in (2, 10):
        ok, pair = solve(5, ell)
        if ok is not True:
            continue
        base, ins = pair
        show("twisted base", base)
        show("untwisted insertion", ins)
        for t in (0, 1, 2, 10):
            copies = 10*t // ell
            layers = [b[:1] + (d[1:] + d[:1])*copies + b[1:]
                      for b, d in zip(base, ins)]
            verify(*layers)
        break
    else:
        for m in (15, 25):
            ok, result = solve(m)
            if result:
                show("direct m="+str(m), result[0])
                verify(*result[0])
            if ok is False:
                break
```
