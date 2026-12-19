```python
from math import comb

def stretch(p, k):
    return tuple(k * a for a in p)

def repeat(p, m):
    return tuple(a for a in p for _ in range(m))

def transpose(p):
    return tuple(sum(a >= j for a in p) for j in range(1, max(p, default=0) + 1))

def lr_tableaux(lam, mu, nu):
    assert len(lam) <= len(nu) and sum(lam) + sum(mu) == sum(nu)
    lam = lam + (0,) * (len(nu) - len(lam))
    assert all(a <= b for a, b in zip(lam, nu))
    rows = [[0] * (b - a) for a, b in zip(lam, nu)]
    cells = [(r, c) for r in range(len(nu))
             for c in range(nu[r] - 1, lam[r] - 1, -1)]
    used = [0] * (len(mu) + 1)

    def visit(i):
        if i == len(cells):
            yield tuple(tuple(row) for row in rows)
            return
        r, c = cells[i]
        j = c - lam[r]
        lo = 1
        if r and lam[r - 1] <= c < nu[r - 1]:
            lo = rows[r - 1][c - lam[r - 1]] + 1
        hi = rows[r][j + 1] if c + 1 < nu[r] else len(mu)
        for t in range(lo, hi + 1):
            if used[t] == mu[t - 1] or (t > 1 and used[t] == used[t - 1]):
                continue
            used[t] += 1
            rows[r][j] = t
            yield from visit(i + 1)
            used[t] -= 1

    yield from visit(0)

def count(triple):
    return sum(1 for _ in lr_tableaux(*triple))

seed = ((4, 2), (4, 2), (6, 4, 2))
conj = tuple(map(transpose, seed))
print("seed:", seed, "conjugate:", conj)
print("M, horizontal, conjugate-horizontal, repeated-row")
for m in range(1, 9):
    h = count(tuple(stretch(p, m) for p in seed))
    params = []
    for T in lr_tableaux(*(stretch(p, m) for p in conj)):
        x, y = T[2].count(3), T[3].count(3)
        expected = (
            (1,) * m, (2,) * m,
            (1,) * (m-x) + (3,) * x,
            (2,) * (m-x-y) + (3,) * y + (4,) * x,
            (1,) * x + (2,) * y + (3,) * (m-x-y),
            (2,) * x + (4,) * (m-x),
        )
        assert T == expected
        params.append((x, y))
    assert sorted(params) == [(x, y) for x in range(m+1) for y in range(m-x+1)]
    v = count(tuple(repeat(p, m) for p in seed)) if m <= 5 else None
    assert h == 2*m+1 and len(params) == comb(m+2, 2)
    assert v is None or v == len(params)
    print(m, h, len(params), v)
print("mixed check: k, M, repeat_M(k*seed), transpose-side count")
for k, m in [(2, 2), (2, 3), (3, 2)]:
    triple = tuple(repeat(stretch(p, k), m) for p in seed)
    dual = tuple(stretch(repeat(p, k), m) for p in conj)
    assert tuple(map(transpose, triple)) == dual
    a, b = count(triple), count(dual)
    assert a == b == comb(2*k+m, m)
    print(k, m, a, b)
```
