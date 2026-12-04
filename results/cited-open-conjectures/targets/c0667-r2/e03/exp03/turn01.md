```python
from fractions import Fraction as F
from functools import lru_cache
from heapq import heappush, heappop
from math import isqrt

def comet_bracket(n):
    # Choose the comet with the smallest Theorem 3.1 upper bound.
    def score(k):
        return (k - 1) ** (n - 2*k - 2)
    k = max(range(3, (n - 2)//2 + 1), key=score)
    m = n - 2*k - 2  # number of path vertices strictly between hubs
    h = (score(k).bit_length() + 1)//2 + 28
    D = 1 << h

    @lru_cache(None)
    def above(a):
        # z=a/D>2: deleting the hubs leaves a positive definite block
        # of zI-A. Count negative eigenvalues of its 2-by-2 Schur complement.
        assert a > 2*D
        prev, cur = 0, 1
        for _ in range(m):
            prev, cur = cur, a*cur - (prev << (2*h))
        # cur = D^m p_m(z). Clear positive denominators in
        # (z-k/z)p_m(z)-p_{m-1}(z) +/- 1.
        diag = (a*a-k*D*D)*cur - ((a*prev) << (2*h))
        off = a << ((m+1)*h)
        return int(diag < off) + int(diag < -off)

    center = isqrt((k*D)**2 // (k-1))
    left, right = center - (1 << 31), center + (1 << 31)
    assert above(left) == 2 and above(right) == 0

    def bracket(rank):
        lo, hi = left, right
        while hi-lo > 1:
            mid = (lo+hi)//2
            if above(mid) >= rank:
                lo = mid
            else:
                hi = mid
        return lo, hi  # lo < D*lambda_rank <= hi

    l1, u1 = bracket(1)
    l2, u2 = bracket(2)
    A = u1-l2
    assert 0 < A-2 == l1-u2
    return k, h, A  # A-2 < 2^h*g(C) < A

def cover(n, U):
    @lru_cache(None)
    def data(x):
        b = max(F(2), x + 1/x - U)
        j = (b*b).__floor__()
        e = 4 if b > 4 else 0
        assert n-2*b-2 > 0
        pref = b*(b-1)*(1-1/(x*x))**2 / (n-2*b-2)
        return j, e, pref

    queue = []
    def push(s, t, depth):
        # Among surviving children, visit floor/defect jumps first.
        same = data(s)[:2] == data(t)[:2]
        heappush(queue, (same, depth, s, t))

    start, end = F(17,16), F(15)
    push(start, end, 0)
    by_gap = by_budget = maxdepth = 0
    min_ratio = None
    unresolved = []
    total_width = F(0)
    while queue:
        _, depth, s, t = heappop(queue)
        maxdepth = max(maxdepth, depth)
        j, e, ps = data(s)
        jt, et, pt = data(t)
        M = n-2*j-e
        if M < 0:
            by_budget += 1
        else:
            lower = ps / t**M
            if lower >= U:
                by_gap += 1
                ratio = lower/U
                min_ratio = ratio if min_ratio is None else min(min_ratio, ratio)
            elif depth == 24 or ((j,e) == (jt,et) and pt / s**M < U):
                # The latter test bounds the pointwise exclusion expression,
                # not the gap of any tree.
                unresolved.append((s, t, (j,jt,e,et)))
            else:
                mid = (s+t)/2
                push(s, mid, depth+1)
                push(mid, t, depth+1)
                continue
        total_width += t-s
    assert total_width == end-start
    runs = []
    for s, t, key in sorted(unresolved):
        if runs and runs[-1][1] == s and runs[-1][2] == key:
            runs[-1] = (runs[-1][0], t, key)
        else:
            runs.append((s,t,key))
    return by_gap, by_budget, maxdepth, (10**6*min_ratio).__floor__(), runs

print("n k h A gapLeaves budgetLeaves maxDepth floor(1e6*minAcceptedLower/U) unresolvedRuns")
solved = []
for n in range(175, 200):
    k, h, A = comet_bracket(n)
    ng, nb, depth, margin, runs = cover(n, F(A, 1 << h))
    print(n, k, h, A, ng, nb, depth, margin, len(runs), flush=True)
    for s, t, key in runs:
        print(f"  [{s},{t}]  (j_left,j_right,e_left,e_right)={key}")
    if not runs:
        solved.append(n)
print("Entire orders excluded for a noncomet minimizer:", solved)
```
