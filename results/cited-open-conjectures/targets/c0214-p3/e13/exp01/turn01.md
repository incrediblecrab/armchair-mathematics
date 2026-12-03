```python
from fractions import Fraction
from itertools import chain
from math import comb, factorial, prod

def diagram(parts):
    return {(i, j) for i, length in enumerate(parts)
            for j in range(i, i + length)}

def inflate(parts, blocks):
    owner = [i for i, size in enumerate(blocks) for _ in range(size)]
    seed = diagram(parts)
    cells = {(a, b) for a in range(len(owner)) for b in range(a, len(owner))
             if (owner[a], owner[b]) in seed}
    rows = [0] * len(owner)
    for a, b in cells:
        rows[a] += 1
    result = tuple(x for x in rows if x)
    assert diagram(result) == cells
    assert all(x > y for x, y in zip(result, result[1:]))
    return result

def calculate(lam, mu):
    cells = sorted(diagram(lam) - diagram(mu))
    d = len(cells)
    lo = mu + (0,) * (len(lam) - len(mu))
    assert all(x <= y for x, y in zip(lo, lam))

    def states(prefix, last):
        i = len(prefix)
        if i == len(lam):
            yield prefix
        else:
            for x in range(lo[i], min(lam[i], max(0, last - 1)) + 1):
                yield from states(prefix + (x,), x)

    ideals = list(states((), lam[0] + 1))
    idx = {u: n for n, u in enumerate(ideals)}
    by_cell = {cell: [] for cell in cells}
    for n, u in enumerate(ideals):
        for i, x in enumerate(u):
            if x < lam[i] and (i == 0 or u[i-1] > x + 1):
                v = u[:i] + (x + 1,) + u[i+1:]
                by_cell[i, i+x].append((n, idx[v]))
    # For each comparable pair, its difference has exactly one row-major
    # addition order. One sweep therefore applies the inclusion zeta matrix.
    edges = list(chain.from_iterable(by_cell[c] for c in cells))
    f = [0] * len(ideals)
    f[idx[lo]] = 1
    top = idx[lam]
    values = [f[top]]
    for t in range(1, d + 2):
        for a, b in edges:
            f[b] += f[a]
        values.append(f[top])
    assert values[:3] == [0, 1, len(ideals)]

    diffs = values[:]
    C = []
    while diffs:
        C.append(diffs[0])
        diffs = [b-a for a, b in zip(diffs, diffs[1:])]
    assert C.pop() == 0 and all(x > 0 for x in C[1:])

    D = factorial(d)
    numer = [0] * (d+1)
    falling = [1]
    for j, count in enumerate(C):
        weight = count * (D // factorial(j))
        for r, s in enumerate(falling):
            numer[r] += weight * s
        falling = [b-j*a for a, b in zip(falling + [0], [0] + falling)]
    slope = sum(Fraction((-1)**(j-1) * C[j], j) for j in range(1, d+1))
    assert slope == Fraction(numer[1], D)
    assert numer[0] == 0 and numer[-1] == C[-1]
    assert sum(numer) == D
    assert sum(x * (d+1)**r for r, x in enumerate(numer)) == D * values[d+1]
    return values, C, numer, D, slope

stair = (5, 4, 3, 2, 1)
values, *_ = calculate(stair, ())
pairs = [(i, j) for i in range(1, 6) for j in range(i, 6)]
den = prod(i+j-1 for i, j in pairs)
assert all(v*den == prod(t+i+j-2 for i, j in pairs)
           for t, v in enumerate(values))

uniform = (3,) * 5
cases = [uniform] + [uniform[:i] + (b,) + uniform[i+1:]
                     for i in range(5) for b in (2, 4)]
results = []
positive = zero = negative = 0
for blocks in cases:
    lam = inflate((5, 4, 2, 1), blocks)
    mu = inflate((3, 1), blocks)
    if blocks == uniform:
        assert lam == (15,14,13,12,11,10,6,5,4,3,2,1)
        assert mu == (9,8,7,3,2,1)
    values, C, numer, D, slope = calculate(lam, mu)
    d = len(C)-1
    counts = tuple(sum((x > 0) - (x < 0) == sign for x in numer[1:])
                   for sign in (1, 0, -1))
    positive += counts[0]
    zero += counts[1]
    negative += counts[2]
    print("blocks", blocks, "d", d, "slope", slope, "signs(+ 0 -)", counts,
          "Omega(2,3)", values[2:4], flush=True)
    results.append((slope, blocks, lam, mu, d, C[1], C[2], C[d]))
    if counts[2]:
        print("WITNESS", lam, mu, "negative coefficients",
              [(r, str(Fraction(x, D))) for r, x in enumerate(numer) if x < 0],
              "C =", C, flush=True)

print("TOTAL nonconstant (+ 0 -)", positive, zero, negative)
print("MIN (slope, blocks, lambda, mu, d, C1, C2, Cd)", min(results))
```
