```python
from collections import defaultdict
from math import factorial

# Sharpen the deletion cutoff within the same endpoint test. For a shape
# lambda of width j, b_lambda counts tableaux whose largest entry is below
# the first row. Write f=f_lambda. Summing (f-b)^2 gives A(m-1,j-1).
# Summing f*b by predecessor mu gives
#   m*S - sum_mu f_mu*f_(mu+first-row box) <= (m-1)*S,
# by the Young branching rule. Also sum b^2 >= S: each mu contributes
# f_mu to b_(mu,1), and these successors are distinct. Consequently
# C-T = 2*sum(f*b)-sum(b^2) <= (2*m-3)*S.
# This gives the uniform degree cutoff d >= 3*m-4, for every m.
M = 45
A = [[1]]
shapes = {(): 1}
equality_cases = []
checked = 0

for m in range(1, M+1):
    nxt = defaultdict(int)
    for p, f in shapes.items():
        for i, v in enumerate(p):
            if i == 0 or p[i-1] > v:
                nxt[p[:i] + (v+1,) + p[i+1:]] += f
        nxt[p+(1,)] += f
    C, T, FB, B2, lost = ([0]*(m+1) for _ in range(5))
    for p, f in nxt.items():
        j = p[0]
        first = 0
        if len(p) == 1 or j > p[1]:
            pred = (j-1,)+p[1:] if j > 1 else ()
            first = shapes[pred]
        b = f-first
        C[j] += f*f
        T[j] += first*first
        FB[j] += f*b
        B2[j] += b*b
    for p, f in shapes.items():
        if p:
            lost[p[0]] += f*nxt[(p[0]+1,)+p[1:]]
    assert sum(C) == factorial(m)
    possible_degrees = []
    for j in range(2,m):
        S = A[-1][j]
        assert T[j] == A[-1][j-1]
        assert C[j]-T[j] == 2*FB[j]-B2[j]
        assert FB[j] == m*S-lost[j] and lost[j] >= S and B2[j] >= S
        assert (m-j)*C[j] <= m*m*S
        assert C[j]-T[j] <= (2*m-3)*S
        if C[j]-T[j] == (2*m-3)*S:
            equality_cases.append((m,j))
        K = (C[j]-T[j]-1)//S
        if K >= 1:
            possible_degrees.append(j+K)
        checked += 1
    if m >= 3:
        assert max(possible_degrees) == 3*m-5
    A.append(C)
    shapes = nxt

print("verified Young-branching cutoff identities for",checked,"interior (m,j)")
print("equality C-T=(2m-3)S exactly at j=m-1 through m=45:",
      equality_cases == [(m,m-1) for m in range(3,M+1)])
# At m>=4, n=k=2m-4 and j=m-1, the unique increasing long permutation
# has a=k=n and its contribution is -1. Thus the uniform *endpoint*
# cutoff is sharp, though that full D is positive (deficit h=1).
for m in (4,12,21,45):
    n = k = 2*m-4
    j, d = m-1, 3*m-5
    e = n*A[m-1][j]+A[m-1][j-1]-A[m][j]
    full = 2*(n-m+1)
    assert e == -1
    print("sharpness (m,n,d), single contribution, full D:",(m,n,d),e,full)

# Enumerate the precise uncomputed intervals of the two partially scanned
# rows, without treating either a negative endpoint or an untested n as D<0.
for m in (22,23):
    spans = defaultdict(list)
    for j in range(2,m):
        S,T,C = A[m-1][j], A[m-1][j-1], A[m][j]
        K = (C-T-1)//S
        for k in range(max(1,7-j),K+1):
            d = j+k
            lo = max(116992, m, k, d+49-m)
            hi = max(K, k-1+(C-k*S-1)//T)
            if lo <= hi:
                spans[d].append((lo,hi))
    count = 0
    for d, z in sorted(spans.items()):
        merged = []
        for lo,hi in sorted(z):
            if merged and lo <= merged[-1][1]+1:
                merged[-1] = merged[-1][0],max(hi,merged[-1][1])
            else:
                merged.append((lo,hi))
        count += sum(hi-lo+1 for lo,hi in merged)
        print("uncomputed m,d,intervals:",m,d,merged)
    print("uncomputed total:",m,count)
```
