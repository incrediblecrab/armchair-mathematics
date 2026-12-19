```python
from collections import Counter
from math import ceil

S = 10**9  # All spectral interval endpoints printed below are divided by S.

def partitions(k, excess):
    # Counts of parts of sizes 1,...,k, in that order.
    if k == 1:
        yield (excess,)
        return
    for t in range(excess // k + 1):
        for prefix in partitions(k - 1, excess - k*t):
            yield prefix + (t,)

def bfs_parent(n, a):
    # a = (a_2,...,a_Delta); labels are assigned in breadth-first order.
    deg = [j for j in range(len(a)+1, 1, -1) for _ in range(a[j-2])]
    deg += [1] * (n - len(deg))
    p = [-1]
    for i, d in enumerate(deg):
        assert i < len(p)
        p.extend([i] * (d - (i != 0)))
    assert len(p) == n
    return p

def subtree_sums(p, x):
    s = x.copy()
    for i in range(len(p)-1, 0, -1):
        s[p[i]] += s[i]
    return s

def wiener(p):
    n = len(p)
    return sum(t*(n-t) for t in subtree_sums(p, [1]*n)[1:])

def distance_product(p, x):
    # (Dx)_root counts each nonroot subtree once. Crossing a parent-child
    # edge decreases distances to its subtree by one and increases all others.
    s = subtree_sums(p, x)
    y = [sum(s[1:])] + [0]*(len(p)-1)
    for i in range(1, len(p)):
        y[i] = y[p[i]] + s[0] - 2*s[i]
    return y

def bounds(p, W):
    x = [1]*len(p)
    for k in range(201):
        y = distance_product(p, x)
        if k == 0:
            assert sum(y) == 2*W
        if k >= 12 and k % 4 == 0:
            # Collatz-Wielandt with x = D^k 1, rounded outwards exactly.
            lo = min(S*v//u for v, u in zip(y, x))
            hi = max((S*v+u-1)//u for v, u in zip(y, x))
            if hi-lo <= 2:
                return lo, hi, k
        x = y
    raise ArithmeticError("Perron interval did not narrow", p)

for d in (4, 5):
    totals = Counter()
    survivors_by_n = {}
    compared = []
    winners, unresolved = [], []

    # Independent coefficient count, after reserving one maximum-degree vertex.
    dp = [1] + [0]*60
    for part in range(1, d):
        for t in range(part, len(dp)):
            dp[t] += dp[t-part]

    for n in range(d*d+2, 61):
        q, r = divmod(n-2, d-1)
        c = [0]*(d-1)
        c[-1] = q
        if r:
            c[r-1] += 1
        c = tuple(c)
        pc = bfs_parent(n, c)
        assert pc == [-1] + [0 if i <= d else 1+(i-d-1)//(d-1)
                             for i in range(1, n)]
        wc = wiener(pc)
        lc, uc, kc = bounds(pc, wc)

        count = kept = 0
        for v in partitions(d-1, n-2-(d-1)):
            a = v[:-1] + (v[-1]+1,)
            if a == c:
                continue
            count += 1
            assert sum(a[:-1]) >= 2
            pb = bfs_parent(n, a)
            wb = wiener(pb)
            if 2*wb*S >= n*uc:
                totals["Wiener_pruned"] += 1
                continue
            kept += 1
            if 2*wb*S >= n*lc:
                totals["Wiener_threshold_straddled"] += 1
            lb, ub, kb = bounds(pb, wb)
            # First two fields enclose rho(B)-rho(C), in units of 1/S.
            row = (lb-uc, ub-lc, n, a, c, wb, wc, (lb,ub,kb), (lc,uc,kc))
            compared.append(row)
            if ub < lc:
                winners.append(row)
            elif lb > uc:
                totals["B_strictly_larger"] += 1
            else:
                unresolved.append(row)

        assert count == dp[n-2-(d-1)]-1
        totals["alternative_sequences"] += count
        survivors_by_n[n] = kept

    totals["survived"] = len(compared)
    totals["counterexamples"] = len(winners)
    totals["unresolved"] = len(unresolved)
    print("Delta", d, "scale", S, "totals", dict(totals))
    print("Wiener survivors (consecutive n starting at", d*d+2, "):",
          list(survivors_by_n.values()))
    print("row format: gap_lo, gap_hi, n, B_counts, C_counts, W(B), W(C),"
          " (B_lo,B_hi,k), (C_lo,C_hi,k)")
    print("Smallest gap lower bounds among direct comparisons:", sorted(compared)[:2])
    if winners:
        print("Certified counterexample:", min(winners))
    if unresolved:
        print("Unresolved example:", min(unresolved))
```
