```python
from itertools import product, combinations
import sympy as sp

z = sp.symbols("z1:6")
T = sp.zeros(6)
for i, t in enumerate(z):
    T[i, i + 1], T[i + 1, i] = t, -t
det = sp.factor(T.det())
assert det == (z[0] * z[2] * z[4])**2
print("Induced P6 Gram determinant:", det)

def test(q):
    K = range(q)

    def add(a, b):
        return a ^ b if q == 4 else (a + b) % q

    def mul(a, b):
        if q != 4:
            return a * b % q
        # F4 = F2[t]/(t^2+t+1), with binary polynomial coefficients.
        p = (a if b & 1 else 0) ^ ((a << 1) if b & 2 else 0)
        return p ^ 7 if p & 4 else p

    neg = [next(b for b in K if add(a, b) == 0) for a in K]
    inv = {a: next(b for b in K if mul(a, b) == 1) for a in K if a}

    def normalize(v):
        s = inv[next(t for t in v if t)]
        return tuple(mul(s, t) for t in v)

    def pairing(u, v):
        return add(add(mul(u[0], v[1]), neg[mul(u[1], v[0])]),
                   add(mul(u[2], v[3]), neg[mul(u[3], v[2])]))

    V = [v for v in product(K, repeat=4) if next((t for t in v if t), 0) == 1]
    index = {v: i for i, v in enumerate(V)}
    n = len(V)
    full = (1 << n) - 1
    N = [sum(1 << j for j, v in enumerate(V) if pairing(u, v)) for u in V]
    closed = [s | (1 << i) for i, s in enumerate(N)]
    F = [full ^ s for s in closed]  # open complement neighborhoods
    assert n == q**3 + q**2 + q + 1
    assert {s.bit_count() for s in F} == {q**2 + q}
    assert all(N[a] & N[b] for a, b in combinations(range(n), 2))  # connected

    e1, f1, e2, f2 = [(1,0,0,0), (0,1,0,0), (0,0,1,0), (0,0,0,1)]
    path = [index[v] for v in (e1, f1, (1,0,1,0), f2, e2)]
    assert all(bool(N[path[i]] & (1 << path[j])) == (j == i + 1)
               for i, j in combinations(range(5), 2))

    # Enumerate ordered induced paths; future vertices must avoid the
    # closed neighborhoods of all earlier vertices except the current tip.
    ordered = [0] * 7
    def extend(tip, allowed, length):
        choices = N[tip] & allowed
        ordered[length + 1] += choices.bit_count()
        if length == 5:
            return
        future = allowed & ~closed[tip]
        while choices:
            bit = choices & -choices
            choices ^= bit
            extend(bit.bit_length() - 1, future, length + 1)

    for i in range(n):
        extend(i, full, 1)
    assert ordered[5] > 0 and ordered[6] == 0

    # A safe robber can always move to another safe point after a lone
    # cop moves to b != r. Count actual moves, not passes.
    escape = {(N[r] & F[b]).bit_count() for b in range(n) for r in range(n) if b != r}
    assert escape == {q*q - 1, q*q}

    # For every co-located start a and every safe robber placement r,
    # construct a legal split and check all robber replies, including pass.
    splits = 0
    for a in range(n):
        for r in range(n):
            if not (F[a] >> r) & 1:
                continue
            candidates = N[a] & N[r]
            assert candidates
            x = (candidates & -candidates).bit_length() - 1
            y = index[normalize(tuple(add(u, v) for u, v in zip(V[x], V[r])))]
            assert x != y and (N[a] >> y) & 1
            assert closed[r] & ~(closed[x] | closed[y]) == 0
            splits += 1

    # Distinguish the degree threshold from actual initial domination.
    pair_min = min((F[a] & F[b]).bit_count() for a, b in combinations(range(n), 2))
    assert pair_min > 0 and (F[index[e1]] & F[index[f1]] & F[index[e2]]) == 0

    print(f"q={q} n={n} complement_degree={F[0].bit_count()} "
          f"induced_P5={ordered[5]//2} induced_P6={ordered[6]//2} "
          f"one_cop_escape_counts={sorted(escape)} two_cop_splits_verified={splits} "
          f"min_common_complement_neighbors_of_pair={pair_min} domination=3 c=2")

for q in (2, 3, 4, 5):
    test(q)
```
