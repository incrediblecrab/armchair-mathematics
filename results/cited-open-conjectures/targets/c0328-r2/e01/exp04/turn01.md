```python
def slopes(rectangles, shift, M):
    """Coefficients through rank M of (1-q) q^shift times a product of Gaussians."""
    p = [0] * (M - shift + 1)
    p[0] = 1
    if len(p) > 1:
        p[1] = -1
    for r, w in rectangles:
        assert min(r, w) >= 0
        r, w = sorted((r, w))
        for i in range(1, r + 1):
            for j in range(len(p) - 1, w + i - 1, -1):
                p[j] -= p[j - w - i]
            for j in range(i, len(p)):
                p[j] += p[j - i]
    return [0] * shift + p

def eq23(parts, width):
    shift = sum(v * (v - 1) for v in parts)
    factors = []
    prefix = 0
    for j, (v, nxt) in enumerate(zip(parts, parts[1:] + (0,)), 1):
        prefix += v
        if v > nxt:
            factors.append((v - nxt, j * (width + 2) - 2 * prefix))
    return shift, factors

def check(t, m):
    d = t * m
    M = 3 * d // 2
    big = slopes([(3*t, m)], 0, M)
    small = slopes([(3, d)], 0, M)
    gap = [x - y for x, y in zip(big, small)]
    for j, g in enumerate(gap):
        if g < 0:
            print("COUNTEREXAMPLE (a,b,c,d), rank, slopes, adjacent difference coefficients:",
                  (3, 3*t, m, d), j, (big[j], small[j]), (sum(gap[:j]), sum(gap[:j+1])))
            raise SystemExit

    tail = (3,) * t
    h, factors = eq23(tail, m)
    assert (h, factors) == (6*t, [(3, d - 4*t)])
    demand = slopes(factors, h, M)
    supplied = demand.copy()
    seen = {tail}

    for k in range(t):
        need = [int(j == 6*k or 6*k + 2 <= j <= d + 2*k) for j in range(M + 1)]
        got = [0] * (M + 1)
        end = 6*k + 1
        for ell in range(t - k + 1):
            u = 3*(t-k) - 2*ell
            parts = (3,)*k + (2,)*ell + (1,)*u
            assert parts not in seen
            seen.add(parts)
            h, factors = eq23(parts, m)
            s = slopes(factors, h, M)
            assert h == 6*k + 2*ell and s[h] == 1
            if ell:
                A = k*(m-4)
                B = A + ell*(m-2)
                C = B + u*m
                assert factors == ([(1, A)] if k else []) + [(1, B), (1, C)]
                assert h <= end + 1 and h+B <= M
                assert min(s[h:h+B+1]) >= 1, (t, m, k, ell, h, B)
                end = h+B
            got = [x+y for x, y in zip(got, s)]
        assert end == d + 2*k
        assert all(x >= y for x, y in zip(got, need)), (t, m, k)
        demand = [x+y for x, y in zip(demand, need)]
        supplied = [x+y for x, y in zip(supplied, got)]

    assert demand == small, ("comparator decomposition", t, m)
    assert all(x >= y for x, y in zip(big, supplied)), ("unselected summands", t, m)
    return big, small, gap

cases = ranks = selected = 0
deepest_tie = None
minimum = None
for t in range(2, 17):
    for m in range(4, 33):
        big, small, gap = check(t, m)
        cases += 1
        ranks += len(gap) - 1
        selected += 1 + t + t*(t+1)//2
        g = min(gap[1:])
        minimum = g if minimum is None else min(minimum, g)
        for j in range(4, len(gap)):
            if gap[j] == 0 and small[j] > 0:
                record = (j, t, m, small[j])
                if deepest_tie is None or j > deepest_tie[0]:
                    deepest_tie = record
        if (t, m) == (2, 4):
            print("Boundary case (3,6,4,8), ranks 0 through 12:")
            print("G(6,4) slopes:", big)
            print("G(3,8) slopes:", small)
            print("Difference slopes:", gap)
print("Parameter pairs, positive ranks, selected summands:", cases, ranks, selected)
print("Minimum first-half slope gap at positive rank:", minimum)
print("Highest-rank positive-slope tie with j>=4 (j,t,m,common slope):", deepest_tie)
print("All comparator decompositions and interval certificates passed.")
```
