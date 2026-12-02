```python
from math import comb
from bisect import bisect_right
from fractions import Fraction
import numpy as np

# Window [0,m); s is the per-member outside cap, r the total cap.
# A union H of disjoint omissions can be split within the two budgets
# iff |H| <= 2r and |H outside| <= 2s: alternate outside points first,
# then continue alternating on the inside points.
M = 36
INF = 3*M + 3
sizes = {}
for n in range(3, M+1):
    for m in range(n+1):
        inside = [sum(comb(m,i) for i in range(min(t,m)+1)) for t in range(n+1)]
        rows = []
        prev = [0]*(n+1)
        for s in range(n-m+1):
            prev = [prev[r] + (comb(n-m,s)*inside[r-s] if r >= s else 0)
                    for r in range(n+1)]
            rows.append(prev)
        sizes[n,m] = rows

def distance_powers(a,b):
    # Binary union word: 1 = omitted by one member, 0 = present in both.
    forbidden = ('0'*(a+b+1), '0'*a+'1'+'0'*b)
    prefixes = sorted({w[:j] for w in forbidden for j in range(len(w))},
                      key=len, reverse=True)
    edges = []
    for i,p in enumerate(prefixes):
        for c in ('0','1'):
            v = p+c
            if not any(v.endswith(w) for w in forbidden):
                j = next(j for j,q in enumerate(prefixes) if v.endswith(q))
                edges.append((i,j,int(c)))
    t = len(prefixes)
    D = np.full((t,t), INF, dtype=np.int16)
    np.fill_diagonal(D, 0)
    powers = [D]
    for _ in range(M):
        E = np.full_like(D, INF)
        for i,j,c in edges:
            np.minimum(E[:,j], D[:,i]+c, out=E[:,j])
        powers.append(E)
        D = E
    return powers

targets = tested = above = winners = 0
best = (Fraction(0), None)
hits = []
for k in range(2,M):
    for a in range(1,k//2+1):
        b = k-a  # reflection covers the reverse split
        P = distance_powers(a,b)
        for n in range(k+1,M+1):
            targets += 1
            benchmark = 1 << (n-k)
            for m in range(n+1):
                # Cyclic trace: choose both interface states. For a fixed
                # pair, minimum inside and minimum outside costs are jointly
                # attainable by concatenating the two minimizing paths.
                I, O = P[m], P[n-m].T
                bucket = np.full(INF+1, INF, dtype=np.int16)
                np.minimum.at(bucket, O.ravel(), (I+O).ravel())
                np.minimum.accumulate(bucket, out=bucket)
                for s,row in enumerate(sizes[n,m]):
                    tested += n-s+1
                    first = max(s, bisect_right(row, benchmark))
                    above += n-first+1
                    cost = int(bucket[2*s])
                    last = min(n, (cost-1)//2)
                    if first <= last:
                        winners += last-first+1
                        if len(hits)<8:
                            hits.append((n,a,b,m,s,first,row[first],benchmark,cost))
                    if (k>=4 and n>=k+2 and 0<m<n and s<=last
                            and last>=1 and row[last]*best[0].denominator >
                            benchmark*best[0].numerator):
                        best = (Fraction(row[last],benchmark),
                                (n,a,b,m,s,last,row[last],benchmark,cost))
print("regional: n<= ", M, "targets", targets, "parameter tuples", tested,
      "strict cardinality passes", above, "passes with zero bad pairs", winners)
print("hits (n,a,b,m,s,r,N,benchmark,min bad union at outside cap):", hits)
print("best valid ratio under stated nondegeneracy filters:",best)
```
