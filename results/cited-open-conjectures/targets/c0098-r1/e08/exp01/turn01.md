```python
from itertools import combinations
from collections import Counter

def check_products(p):
    pts = [(x, y) for y in range(1, p) for x in range(p)]
    idx = {a: i for i, a in enumerate(pts)}
    N = len(pts)
    inv = [pow(y, -1, p) if y else 0 for y in range(p)]
    mul = [[idx[((x + y*u) % p, y*v % p)] for u, v in pts] for x, y in pts]
    ii = [idx[(-x*inv[y] % p, inv[y])] for x, y in pts]

    def direction(dx, dy, dz):
        a = next(t % p for t in (dx, dy, dz) if t % p)
        return tuple(t*inv[a] % p for t in (dx, dy, dz))

    for i, (x, y) in enumerate(pts):
        for j, (u, v) in enumerate(pts):
            q = mul[ii[i]][j]
            b, a = pts[q]
            assert direction(u-x, -y, v) == direction(b, -1, a)
    assert len({direction(b, -1, a) for b, a in pts}) == N

    lines = set()
    for a in range(p):
        lines.add(sum(1 << i for i, (x,y) in enumerate(pts) if y == a))
        for b in range(p):
            lines.add(sum(1 << i for i, (x,y) in enumerate(pts) if (x-a*y-b) % p == 0))
    def rich(mask):
        return max((mask & l).bit_count() for l in lines)

    # Independent right translations preserve both line richness and
    # product size: (Xg)^(-1)(Yh) = g^(-1)(X^(-1)Y)h.
    seen, reps = set(), []
    for n in range(1, p):
        for S in combinations(range(N), n):
            mask = sum(1 << i for i in S)
            if mask in seen:
                continue
            orbit = {sum(1 << mul[i][g] for i in S) for g in range(N)}
            seen.update(orbit)
            k = rich(mask)
            assert all(rich(m) == k for m in orbit)
            assert rich(sum(1 << ii[i] for i in S)) == k
            reps.append((S, k, len(orbit)))
    quotient_bits = [[1 << mul[ii[i]][j] for j in range(N)] for i in range(N)]
    tested = tight = informative = 0
    for X, kx, wx in reps:
        for Y, ky, wy in reps:
            out = 0
            for i in X:
                for j in Y:
                    out |= quotient_bits[i][j]
            lb = min(p, len(X)+len(Y)-min(kx,ky))
            assert out.bit_count() >= lb, (p, X, Y, out, lb)
            tested += wx*wy
            informative += wx*wy*(lb > max(len(X),len(Y)))
            tight += wx*wy*(lb > max(len(X),len(Y)) and lb == out.bit_count())
    assert tested == len(seen)**2
    print("p, orbit reps, ordered pairs with both sizes <p, improved over max, improved and tight:",
          p, len(reps), tested, informative, tight, flush=True)

for p in (2, 3, 5):
    check_products(p)

def budgets(k, r, remaining, floor):
    if not r:
        yield ()
        return
    for d in range(floor, remaining//r+1):
        for tail in budgets(k, r-1, remaining-d, d):
            yield (d,)+tail

def maxpop(ds, caps, k):
    # All pair cuts are equivalent to the two largest n_i+d_i summing to <= L.
    if min(caps) < 1:
        return 0
    L = 30+k
    best = 0
    for i, (di, ui) in enumerate(zip(ds,caps)):
        for t in range(di+1, di+ui+1):
            # Realize t as the maximum score, attained by section i.
            lim = min(t, L-t)
            others = [min(u, lim-d) for j,(d,u) in enumerate(zip(ds,caps)) if j != i]
            if min(others) >= 1:
                best = max(best, t-di+sum(others))
    return best

for k in range(3, 9):
    raw = old = new = 0
    by_r = Counter()
    needed = Counter()
    for r in range(2, 30//k+1):
        for ds in budgets(k, r, 30, k):
            raw += 1
            E = 30-sum(ds)
            caps = [min(30-d-max(ds[:i]+ds[i+1:]), E+(r-2)*min(k,d-k+1))
                    for i,d in enumerate(ds)]
            if min(caps) < 1 or sum(caps) < 31-k:
                continue
            old += 1
            if maxpop(ds, caps, k) < 31-k:
                continue
            new += 1
            by_r[r] += 1
            needed.update(set(ds))
    print("p=31 k, raw budgets, old survivors, pair-cut survivors, by r, d appearing:",
          k, raw, old, new, sorted(by_r.items()), sorted(needed), flush=True)
```
