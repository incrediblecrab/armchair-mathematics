```python
from math import factorial
from collections import defaultdict

# Deleting one of the m-j entries outside a canonically chosen LIS retains
# length j. The standardized result, deleted position and rank recover the
# marked permutation. Thus (m-j)A(m,j) <= m^2 A(m-1,j).
# For 2 <= j < m, d >= m^2+m-1 implies k=d-j >= m^2, so k*S >= C.
# The boundary summands at j=1,m are a-1 and n-a respectively.

def short_rows(M):
    shapes = {(): 1}
    rows = [[1]]
    for s in range(1, M+1):
        nxt = defaultdict(int)
        for p, f in shapes.items():
            for i, v in enumerate(p):
                if i == 0 or p[i-1] > v:
                    nxt[p[:i] + (v+1,) + p[i+1:]] += f
            nxt[p+(1,)] += f
        row = [0]*(s+1)
        for p, f in nxt.items():
            row[p[0]] += f*f
        assert sum(row) == factorial(s)
        rows.append(row)
        shapes = nxt
    return rows

A = short_rows(30)

def residual(m):
    intervals = defaultdict(list)
    largest_d = 0
    for j in range(2, m):
        S, T, C = A[m-1][j], A[m-1][j-1], A[m][j]
        assert (m-j)*C <= m*m*S
        K = (C-T-1)//S
        largest_d = max(largest_d, j+K if K >= 1 else 0)
        for k in range(max(1, 7-j), K+1):
            d = j+k
            # At a=n negativity ends at K. At a=k use the other bound.
            hi = max(K, k-1+(C-k*S-1)//T)
            lo = max(193, m, k, d+49-m)
            # Here m<=30, so n>=193 automatically has gap >8.
            if lo <= hi:
                intervals[d].append((lo, hi))
    merged = {}
    for d, spans in sorted(intervals.items()):
        u = []
        for l, r in sorted(spans):
            if u and l <= u[-1][1]+1:
                u[-1] = (u[-1][0], max(r, u[-1][1]))
            else:
                u.append((l,r))
        merged[d] = u
    return largest_d, merged

for m in range(3,31):
    bound, rem = residual(m)
    sizes = {d:sum(r-l+1 for l,r in z) for d,z in rem.items()}
    last = max((r for z in rem.values() for _,r in z), default=0)
    print("m,endpoint_d_max,residual_count,last_n =", m,bound,sum(sizes.values()),last,
          "by_d =", sizes if m <= 22 else (min(sizes,default=None),max(sizes,default=None)))
```
