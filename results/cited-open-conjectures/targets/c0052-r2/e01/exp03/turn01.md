```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from itertools import product
from math import comb

# A tree is its tuple of children; a forest is a tuple of trees.
@cache
def forests(n):
    if n == 0:
        return ((),)
    return tuple((children,) + rest
                 for size in range(1, n + 1)
                 for children in forests(size - 1)
                 for rest in forests(n - size))

def typ(level, degree):
    return 2 if degree % 2 else level % 2  # x=ee, y=oe, z=odd degree

def local_moves(level, old_parity):
    out = Counter()
    for size in (1, 2, 3):
        for forest in forests(size):
            delta = [0, 0, 0]
            delta[typ(level, old_parity)] -= 1
            delta[typ(level, old_parity + len(forest))] += 1
            def visit(children, lev):
                delta[typ(lev, len(children))] += 1
                for child in children:
                    visit(child, lev + 1)
            for child in forest:
                visit(child, level + 1)
            dx, dy, dz = delta
            assert dx + dy + dz == size and dy + dz >= 0
            out[size, dy, dz] += 1
    return out

local = (local_moves(0, 0), local_moves(1, 0), local_moves(0, 1))
assert local[2] == local_moves(1, 1)

@cache
def kernel(r):
    result = []
    for j in product(range(r + 1), repeat=3):
        if not 1 <= sum(j) <= r:
            continue
        moves = {(0, 0, 0): 1}
        for kind, count in enumerate(j):
            for _ in range(count):
                nxt = Counter()
                for (used, b, c), v in moves.items():
                    for (s, db, dc), w in local[kind].items():
                        if used + s <= r:
                            nxt[used + s, b + db, c + dc] += v * w
                moves = nxt
        result.append((j, [(db, dc, w) for (s, db, dc), w in moves.items() if s == r]))
    return result

def insert(f, n, r):
    out = Counter()
    for (b, c), v in f.items():
        a = n + 1 - b - c
        for (jx, jy, jz), moves in kernel(r):
            if jx > a or jy > b or jz > c:
                continue
            ways = v * comb(a, jx) * comb(b, jy) * comb(c, jz)
            for db, dc, w in moves:
                bb, cc = b + db, c + dc
                if bb + cc <= 10:
                    out[bb, cc] += ways * w
    assert all(min(b, c, n+r+1-b-c) >= 0 and b % 2 == c % 2 == (n+r) % 2
               and w == out[c, b] for (b, c), w in out.items())
    return out

def sign(x):
    return (x > 0) - (x < 0)

for motif in ((2, 3), (3, 2)):
    f, n, total = {(0, 0): 1}, 0, 1
    signs, degenerate, failures = Counter(), Counter(), []
    trends = defaultdict(list)
    for k in range(1, 121):
        for r in motif:
            f = insert(f, n, r)
            if n + r <= 10:
                v = n + 1
                total *= v * comb(v + 2*r, r) // (v + 2*r)
                assert sum(f.values()) == total
            n += r
        if k < 2:
            continue
        i = n // 2 - 4
        row = [0] * 5
        for (b, c), w in f.items():
            if (n + 1 - b - c) // 2 == i:
                row[b // 2] += w
        assert row == row[::-1]
        A, B, C = row[:3]
        if A:
            D, U, V = B*B - 4*A*(C-2*A), B-4*A, C-2*B+2*A
            signs[tuple(map(sign, (D, U, V)))] += 1
            if min(D, U, V) < 0:
                failures.append((k, i, A, B, C, D, U, V))
            trends[k % 2].append((k, Fraction(D, A*A), Fraction(U, A), Fraction(V, A)))
            if k in (2, 3):
                print("sample motif,k,i,(A,B,C),(D,B-4A,P(-1)):",
                      motif, k, i, (A, B, C), (D, U, V))
        else:
            # Actual polynomial is t*(B+C*t+B*t^2).
            degenerate["zero" if not (B or C) else "nonzero"] += 1
            if B and C*C < 4*B*B:
                failures.append((k, i, A, B, C, C*C-4*B*B))
    print("motif, quartic sign counts (D,U,V), A=0 counts, failures:",
          motif, dict(signs), dict(degenerate), len(failures))
    if failures:
        print("first exact failure:", failures[0])
    for parity, records in sorted(trends.items()):
        for col, name in enumerate(("D/A^2", "U/A", "V/A"), 1):
            values = [rec[col] for rec in records]
            lo = min(records, key=lambda rec: rec[col])
            hi = max(records, key=lambda rec: rec[col])
            print("k parity", parity, name, "(k,floor(10^6*value)) min,max:",
                  (lo[0], (10**6)*lo[col] // 1), (hi[0], (10**6)*hi[col] // 1),
                  "successive change signs:", dict(Counter(sign(b-a) for a,b in zip(values, values[1:]))))
```
