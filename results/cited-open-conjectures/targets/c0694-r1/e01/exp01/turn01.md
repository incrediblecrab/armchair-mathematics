```python
from itertools import combinations, permutations, product
from math import comb, factorial
from collections import Counter
import sympy as sp

# F_8 = F_2[u]/(u^3+u+1); point 8 is infinity.
def mul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a = (a << 1) ^ (0b1011 if a & 4 else 0)
        b >>= 1
    return r

F = range(8)
M = [[mul(a, b) for b in F] for a in F]
inv = [0] + [M[a].index(1) for a in range(1, 8)]

def quotient(a, b):
    return M[a][inv[b]] if b else 8

def parity(p):
    return sum(a > b for a, b in combinations(p, 2)) % 2

H = set()
for a, b, c, d in product(F, repeat=4):
    if M[a][d] ^ M[b][c] == 1:
        H.add(tuple(quotient(M[a][z] ^ b, M[c][z] ^ d) for z in F)
              + (quotient(a, c),))
ident = tuple(range(9))
assert len(H) == 504 and all(not parity(h) for h in H)
max_fixed = max(sum(x == y for x, y in enumerate(h)) for h in H if h != ident)
normalizer = {tuple(h.index(i) for i in range(3)): h + (9,) for h in H}
assert len(normalizer) == 9 * 8 * 7
print("H order, maximum nonidentity fixed points in degree 9:", len(H), max_fixed)

def neighbor(p, i, j):
    # For right-acting permutations, (i j)p swaps positions in p.
    q = list(p)
    q[i], q[j] = q[j], q[i]
    triple = tuple(x for x in q if x != 9)[:3]
    h = normalizer[triple]
    return tuple(h[x] for x in q)  # canonical representative of (i j)pH

def test(n, blocks):
    reps = []
    for tail in permutations(range(3, 9)):
        p = (0, 1, 2) + tail
        if n == 9:
            reps.append(p)
        else:
            reps.extend(p[:i] + (9,) + p[i:] for i in range(10))
    reps.sort()
    even = [p for p in reps if not parity(p)]
    odds = {p for p in reps if parity(p)}
    assert len(even) == len(odds) == factorial(n) // (2 * len(H))

    # Aggregate equations, not unknowns: selection is NOT assumed invariant
    # under the labeled-block stabilizer K. Its even part acts transitively
    # on the even half of each K-orbit.
    gens = []
    start = 0
    for size in blocks:
        gens.extend((i, i + 1) for i in range(start, start + size - 1))
        start += size
    orbit = {}
    seeds = []
    for p in reps:
        if p in orbit:
            continue
        k = len(seeds)
        seeds.append(p)
        orbit[p] = k
        stack = [p]
        while stack:
            q = stack.pop()
            for i, j in gens:
                v = neighbor(q, i, j)
                if v not in orbit:
                    orbit[v] = k
                    stack.append(v)
    assert len(orbit) == len(reps)

    s = len(seeds)
    rhs = sp.Matrix([sum(orbit[p] == k for p in odds) for k in range(s)])
    types = {}
    row_degree = Counter()
    swaps = list(combinations(range(n), 2))
    for p in even:
        targets = [neighbor(p, i, j) for i, j in swaps]
        assert len(set(targets)) == len(swaps) and all(v in odds for v in targets)
        row_degree.update(targets)
        counts = Counter(orbit[v] for v in targets)
        profile = tuple(counts[k] for k in range(s))
        assert types.setdefault(orbit[p], profile) == profile
    assert set(row_degree) == odds and set(row_degree.values()) == {comb(n, 2)}

    # For any cover, x[k] counts selected even columns in orbit k.
    # Summing the original coverage-one equations within odd orbits gives Qx=b.
    Q = sp.Matrix.hstack(*(sp.Matrix(types[k]) for k in range(s)))
    det = Q.det()
    assert det != 0
    x = Q.inv() * rhs
    assert Q * x == rhs and any(v.q != 1 for v in x)
    print(f"\nn={n}, incidence={len(odds)}x{len(even)}, degree={len(swaps)}, "
          f"required columns={len(odds)//len(swaps)}")
    print("labeled contiguous block sizes:", blocks)
    print("orbit seeds, zero-based:", ["".join(map(str, p)) for p in seeds])
    print("Q:", Q.tolist())
    print("b:", list(rhs), "det(Q):", det)
    print("unique forced orbit counts:", list(x), "=> no integer exact cover")

test(9, (5, 2, 2))
test(10, (4, 4, 2))
```
