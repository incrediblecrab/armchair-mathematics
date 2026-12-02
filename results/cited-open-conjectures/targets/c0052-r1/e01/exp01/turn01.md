```python
from collections import Counter, defaultdict
from functools import cache
from itertools import permutations
from math import comb
from sympy import Poly, symbols

t = symbols("t")
R = 32
one = {(0, 0, 0): 1}
units = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
series = [[{e: 1}] for e in units]

def add_product(out, left, right):
    for (a, b, c), v in left.items():
        for (i, j, k), w in right.items():
            out[a+i, b+j, c+k] += v*w

# [u^n] of X=x+uYZ, Y=y+uXZ, Z=z+uXY.
for n in range(1, R+1):
    for i, j, k in [(0, 1, 2), (1, 0, 2), (2, 0, 1)]:
        out = defaultdict(int)
        for h in range(n):
            add_product(out, series[j][h], series[k][n-1-h])
        series[i].append(dict(out))

@cache
def monomial(e, n):
    if sum(e) == 0:
        return one if n == 0 else {}
    i = next(i for i in range(3) if e[i])
    if sum(e) == 1:
        return series[i][n]
    rest = tuple(v - (j == i) for j, v in enumerate(e))
    out = defaultdict(int)
    for h in range(n+1):
        add_product(out, series[i][h], monomial(rest, n-h))
    return dict(out)

def insert(F, n):
    out = Counter()
    for e, v in F.items():
        for key, w in monomial(e, n).items():
            out[key] += v*w
    vertices = sum(next(iter(F)))
    assert all(sum(e) == vertices+n for e in out)
    assert sum(out.values())*(2*n+vertices) == (
        sum(F.values())*vertices*comb(2*n+vertices, n))
    return out

def sturm(coeff):
    P = Poly.from_list(coeff[::-1], t, domain="ZZ")
    Q = P.sqf_part()
    chain = [Q, Q.diff().primitive()[1]]
    while chain[-1].degree() > 0:
        f, g = chain[-2:]
        rem = f.prem(g)
        assert not rem.is_zero
        # prem = LC(g)^(deg(f)-deg(g)+1) times the rational remainder.
        if g.LC() > 0 or (f.degree()-g.degree()+1) % 2 == 0:
            rem = -rem
        chain.append(rem.primitive()[1])
    pos = [1 if f.LC() > 0 else -1 for f in chain]
    neg = [s*(-1)**f.degree() for s, f in zip(pos, chain)]
    def variations(signs):
        return sum(a != b for a, b in zip(signs, signs[1:]))
    return Q.degree(), variations(neg), variations(pos)

total = Counter()
first_bad = None
for prefix in permutations((1, 2, 3)):
    F = {units[0]: 1}
    for size in prefix:
        F = insert(F, size)
    stats = Counter()
    max_degree = 0
    for r in range(8, R+1):
        profile = insert(F, r)
        rows = defaultdict(Counter)
        for (ee, oe, odd_degree), count in profile.items():
            rows[ee//2][oe//2] += count
        for i, row in sorted(rows.items()):
            d = max(row)
            coeff = [row[j] for j in range(d+1)]
            if not d:
                stats["constant"] += 1
                continue
            q, vm, vp = sturm(coeff)
            stats["nonconstant"] += 1
            stats["repeated_root"] += (q < d)
            stats["zero_at_origin"] += (coeff[0] == 0)
            max_degree = max(max_degree, d)
            if vm-vp != q:
                stats["failures"] += 1
                if first_bad is None:
                    first_bad = (prefix+(r,), i, coeff, q, vm, vp)
                    print("COUNTEREXAMPLE (M, i, coeff ascending, deg Q, V-, V+):",
                          first_bad, flush=True)
            if prefix == (1, 2, 3) and r == 8 and i == 3:
                print("Example (M, i, coeff ascending, deg Q, V-, V+):",
                      prefix+(r,), i, coeff, q, vm, vp)
    print("prefix", prefix, "prefix trees", sum(F.values()),
          "max degree", max_degree, dict(stats), flush=True)
    total.update(stats)
print("TOTAL", dict(total), "first failure", first_bad)
```
