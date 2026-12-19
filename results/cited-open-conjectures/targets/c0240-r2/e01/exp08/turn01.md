```python
from math import comb
from itertools import accumulate
from collections import Counter

def budgets(m):
    H = list(accumulate(comb(m, j) for j in range((m + 1) // 2)))
    for s in range(1, len(H)):
        for r in range(s):
            N = H[r] * (2 * H[s] - H[r])
            min_ab = 2*m - ((N - 1).bit_length() - 1)
            yield r, s, N, min_ab

def trace_coeffs(m, a, b):
    # Pack x^i y^j in slot i*(m+1)+j. Each coefficient is at most 4^m.
    bits = 2*m + 1
    mask = (1 << bits) - 1
    d = a + 1
    edges = [[] for _ in range(d*d)]
    for p in range(d):
        for q in range(d):
            for e in (0, 1):
                for o in (0, 1):
                    P = min(a, p+1) if e else 0
                    Q = min(a, q+1) if o else 0
                    if (P == a and Q >= b) or (q == a and P >= b):
                        continue
                    shift = bits * ((1-e)*(m+1) + 1-o)
                    edges[p*d+q].append((P*d+Q, shift))
    trace = 0
    for start in range(d*d):
        v = {start: 1}
        for _ in range(m):
            w = {}
            for i, val in v.items():
                for j, shift in edges[i]:
                    w[j] = w.get(j, 0) + (val << shift)
            v = w
        trace += v.get(start, 0)
    return [[(trace >> (bits*(i*(m+1)+j))) & mask
             for j in range(m+1)] for i in range(m+1)]

def direct_coeffs(m, a, b):
    n = 2*m
    B = list(range(0, 2*a, 2)) + list(range(2*(a-b)+1, 2*a, 2))
    shifts = [sum(1 << ((v+k) % n) for v in B) for k in range(n)]
    even = sum(1 << (2*i) for i in range(m))
    odd = even << 1
    C = [[0]*(m+1) for _ in range(m+1)]
    for holes in range(1 << n):
        if all(holes & T for T in shifts):
            C[(holes & even).bit_count()][(holes & odd).bit_count()] += 1
    return C

stats = Counter()
for m in range(3, 11):
    bs = list(budgets(m))
    for a in range(3, m+1):
        for b in range(1, a-1):
            eligible = [(r,s,N) for r,s,N,L in bs if a+b >= L]
            if not eligible:
                continue
            C = trace_coeffs(m, a, b)
            if m <= 6:
                assert C == direct_coeffs(m, a, b)
            for r,s,N in eligible:
                same = sum(sum(row[:2*s+1]) for row in C[:2*r+1])
                mixed = sum(sum(row[:r+s+1]) for row in C[:r+s+1])
                stats[bool(same), bool(mixed)] += 1
                if (m,a,b,r,s) == (8,7,5,0,1):
                    print("sample (m,a,b,r,s), N, threshold, same, mixed, C[0,2], C[1,1]:",
                          (m,a,b,r,s), N, 1 << (2*m-a-b), same, mixed, C[0][2], C[1][1])
                if not (same or mixed):
                    print("COUNTEREXAMPLE:", (m,a,b,r,s), N, 1 << (2*m-a-b))
print("m<=10: size-screened =", sum(stats.values()),
      "by (same has obstruction, mixed has obstruction) =", sorted(stats.items()))

# Two explicit nonzero-coefficient witnesses for the broader screen:
# k=ceil(m/L) holes at 0,L,...,(k-1)L meet every cyclic L-run.
# L=a in both rows obstructs mixed budgets; L=b in just the odd row
# obstructs same budgets, since every translate uses >=b consecutive odds.
totals = Counter()
survivors = []
for m in range(3, 101):
    for r,s,N,L in budgets(m):
        for a in range(3, m+1):
            low, high = max(1, L-a), a-2
            if low > high:
                continue
            count = high-low+1
            totals["size-screened"] += count
            if a*(r+s) >= m:
                totals["mixed long-run witness"] += count
                continue
            hi = min(high, (m-1)//(2*s))
            left = max(0, hi-low+1)
            totals["same short-run witness after mixed screen"] += count-left
            totals["remaining"] += left
            if left and len(survivors) < 10:
                survivors.append((m,a,low,r,s,N))
print("m<=100:", dict(totals), "first remaining:", survivors)
```
