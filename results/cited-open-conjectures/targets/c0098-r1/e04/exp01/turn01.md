```python
from itertools import combinations, count
from math import gcd, lcm, comb
from sympy import primerange, primitive_root

def direct(p, a, b):
    pts = [(t, pow(t, a, p), pow(t, b, p)) for t in range(p)]
    inv = [0] + [pow(x, -1, p) for x in range(1, p)]
    dirs = set()
    for (x, y, z), (X, Y, Z) in combinations(pts, 2):
        k = inv[(X - x) % p]
        dirs.add((1, (Y - y) * k % p, (Z - z) * k % p))
    return pts, dirs

def affine_basis(p, pts):
    assert pts[0] == (0, 0, 0)
    for u, v, w in combinations(pts[1:], 3):
        x, y, z = u
        X, Y, Z = v
        i, j, k = w
        det = (x*(Y*k-Z*j) - y*(X*k-Z*i) + z*(X*j-Y*i)) % p
        if det:
            return (pts[0], u, v, w), det
    raise AssertionError("planar survivor")

def search(p):
    n = p - 1
    g = int(primitive_root(p))
    ratios = [0, *range(2, p)]
    invden = [pow(1-r, -1, p) for r in ratios]
    slopes, step, period = {}, {}, {}
    for e in range(2, p):
        slopes[e] = [(1-pow(r, e, p))*k % p for r, k in zip(ratios, invden)]
        mult = pow(g, e-1, p)
        step[e] = [mult*x % p for x in range(p)]
        period[e] = n // gcd(n, e-1)

    marked = [0] * (p*p)
    stamps = count(1)

    def orbit_count(a, b, cap):
        # Exact if <= cap; otherwise a certified lower bound from disjoint orbits.
        stamp = next(stamps)
        fx, fy = step[a], step[b]
        nx, ny = period[a], period[b]
        nxy = lcm(nx, ny)
        total = 0
        for A, B in zip(slopes[a], slopes[b]):
            if marked[A*p+B] == stamp:
                continue
            size = (nxy if B else nx) if A else (ny if B else 1)
            total += size
            if total > cap:
                return total
            x, y = A, B
            for _ in range(size):
                marked[x*p+y] = stamp
                x, y = fx[x], fy[y]
            assert (x, y) == (A, B)
        return total

    control = None
    if n % 3 == 0:
        h = n // 3
        a, b = 1+h, 1+2*h
        control = orbit_count(a, b, p*p)
        assert control == len(direct(p, a, b)[1]) == p+2

    best = len(direct(p, 1+n//2, n)[1])
    winners = []
    tested = survivors = 0
    for a, b in combinations(range(2, p), 2):
        tested += 1
        d = orbit_count(a, b, p)
        if p == 19:
            exact = len(direct(p, a, b)[1])
            assert orbit_count(a, b, p*p) == exact
            assert d <= exact and (d > p or d == exact)
        if d <= p:
            pts, dirs = direct(p, a, b)
            assert len(pts) == len(set(pts)) == p and len(dirs) == d
            basis, det = affine_basis(p, pts)
            print("SURVIVOR", (p, a, b), "basis", basis, "det", det,
                  "directions", sorted(dirs), flush=True)
            survivors += 1
        elif d <= best:
            # Already rejected as a counterexample; resolve possible minimum.
            d = orbit_count(a, b, best)
        if d < best:
            best, winners = d, []
        if d == best:
            winners.append((a, b))

    assert tested == comb(p-2, 2) and winners
    assert len(direct(p, *winners[0])[1]) == best
    print("p", p, "tested", tested, "survivors", survivors, "min", best,
          "gap", best-p, "minimizers", len(winners), "first", winners[0],
          "cubic_control", control, flush=True)
    return tested, survivors, control is not None

rows = [search(int(p)) for p in primerange(19, 252)]
print("TOTAL primes", len(rows), "graphs", sum(r[0] for r in rows),
      "survivors", sum(r[1] for r in rows),
      "p+2 controls verified", sum(r[2] for r in rows))
```
