```python
def slopes(factors, shift, M):
    """Coefficients through M of (1-q) q^shift times a product of Gaussians."""
    if shift > M or any(w < 0 for r, w in factors):
        return [0] * (M + 1)
    L = M - shift
    p = [1] + [0] * L
    for r, w in factors:
        r, w = sorted((r, w))
        for t in range(1, r + 1):
            for k in range(t, L + 1):
                p[k] += p[k - t]
            for k in range(L, w + t - 1, -1):
                p[k] -= p[k - w - t]
    return [0] * shift + [p[0]] + [x - y for x, y in zip(p[1:], p)]

def term23(lam, c, M):
    factors, total = [], 0
    for z, (u, v) in enumerate(zip(lam, lam[1:] + (0,)), 1):
        total += u
        if u > v:
            factors.append((u - v, z * (c + 2) - 2 * total))
    return slopes(factors, sum(u * (u - 1) for u in lam), M)

def partitions(n, cap):
    if n == 0:
        yield ()
    for u in range(min(n, cap), 0, -1):
        for rest in partitions(n - u, u):
            yield (u,) + rest

cases = degrees = assigned = unused_checked = 0
min_D = min_interior = None
boundary = []
for h in range(2, 13):
    for c in range(4, 37):
        b, d, M = 3*h, h*c, 3*h*c//2
        wide = slopes([(b, c)], 0, M)
        narrow = slopes([(3, d)], 0, M)
        D = [x - y for x, y in zip(wide, narrow)]
        if min(D) < 0:
            k = next(k for k, v in enumerate(D) if v < 0)
            print("COUNTEREXAMPLE (a,b,c,d,k,wide_slope,narrow_slope):",
                  (3, b, c, d, k, wide[k], narrow[k]))
            raise SystemExit
        cases += 1
        degrees += M + 1
        min_D = min(D) if min_D is None else min(min_D, min(D))
        m = min(D[4:])
        min_interior = m if min_interior is None else min(min_interior, m)
        if c == 4:
            boundary.append((h, wide[M-1], narrow[M-1], D[M]))
        if (h, c) == (2, 4):
            print("Example (3,6,4,8), slopes k=0..12:")
            print("wide", wide, "narrow", narrow, "difference", D)

        tail_lam = (3,) * h
        tail = term23(tail_lam, c, M)
        assert tail == slopes([(3, d - 4*h)], 6*h, M), ("tail", h, c)
        unused = [x - y for x, y in zip(wide, tail)]
        seen = {tail_lam}
        prev = narrow
        for i in range(h):
            nxt = slopes([(3, d - 4*(i+1))], 6*(i+1), M)
            demand = [int(k == 6*i or 6*i+2 <= k <= d+2*i)
                      for k in range(M+1)]
            assert [x-y for x,y in zip(prev,nxt)] == demand, ("demand", h, c, i)
            prev = nxt
            end = 6*i + 1
            supply = [0] * (M+1)
            for j in range(h-i+1):
                lam = (3,)*i + (2,)*j + (1,)*(3*(h-i)-2*j)
                assert lam not in seen
                seen.add(lam)
                assigned += 1
                T = term23(lam, c, M)
                s, B = 6*i + 2*j, i*(c-4) + j*(c-2)
                assert min(T) >= 0 and T[s] == 1, ("start", h, c, i, j)
                if j:
                    assert s <= end+1 and s+B <= M and min(T[s:s+B+1]) >= 1, (
                        "coverage", h, c, i, j, s, B, end)
                    end = s+B
                supply = [x+y for x,y in zip(supply,T)]
            assert end == d+2*i and all(x >= y for x,y in zip(supply,demand))
            unused = [x-y for x,y in zip(unused,supply)]
        assert prev == tail and min(unused) >= 0, ("unused sum", h, c)

        if h <= 5 and c <= 12:
            for lam in partitions(b, b):
                if lam not in seen:
                    T = term23(lam, c, M)
                    assert min(T) >= 0, ("unused summand", h, c, lam)
                    unused = [x-y for x,y in zip(unused,T)]
                    unused_checked += 1
            assert not any(unused), ("full identity (23)", h, c)

print("h=2..12, c=4..36; cases, left-half degrees, assigned non-tail summands:",
      cases, degrees, assigned)
print("Minimum D overall and over k>=4:", min_D, min_interior)
print("Individual unused summands checked for h<=5, c<=12:", unused_checked)
print("c=4: (h, wide slope at M-1, narrow slope at M-1, D(M)):", boundary)
```
