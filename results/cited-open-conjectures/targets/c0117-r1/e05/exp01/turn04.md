```python
from bisect import bisect_left
from itertools import permutations
from math import comb

def cat(m):
    return comb(2*m, m)//(m+1)

def lis(w):
    t = []
    for z in w:
        j = bisect_left(t, z)
        if j == len(t):
            t.append(z)
        else:
            t[j] = z
    return len(t)

def rsk(w):
    t, u = [], []
    for s, z in enumerate(w, 1):
        for i, row in enumerate(t):
            j = bisect_left(row, z)
            if j == len(row):
                row.append(z)
                u[i].append(s)
                break
            row[j], z = z, row[j]
        else:
            t.append([z])
            u.append([s])
    return t, u

def inverse(t, u):
    t = [row.copy() for row in t]
    n = sum(map(len, u))
    where = [None]*(n+1)
    for i, row in enumerate(u):
        for s in row:
            where[s] = i
    out = []
    for s in range(n, 0, -1):
        i = where[s]
        z = t[i].pop()
        for row in reversed(t[:i]):
            j = bisect_left(row, z)-1
            assert j >= 0
            row[j], z = z, row[j]
        out.append(z)
    return tuple(reversed(out))

def project(t, m, k):
    # The i-th entry in the rightmost column is at least k*i:
    # its entire northwest i-by-k rectangle has already been filled.
    S = [row[-1] for row in t if len(row) == k]
    assert all(v >= k*i for i, v in enumerate(S, 1))
    other = sorted(set(range(1, m+1)).difference(S))
    rank = {v: i for i, v in enumerate(other, 1)}
    residual = [[rank[v] for v in (row[:-1] if len(row)==k else row)]
                for row in t]
    aux = [[v] for v in other]
    for i, v in enumerate(S):
        assert aux[i][0] < v
        aux[i].append(v)
    return residual, aux, len(S)

# Test the injection giving P[m,k] <= (Cat(m)-Cat(m-1))*P[m-1,k-1]
# for k>=3, the missing inequality for the a=1 endpoint for arbitrary m.
rows = {2: [0,1,1]}
for m in range(3, 9):
    seen = set()
    counts = [0]*(m+1)
    weak = cat(m)-cat(m-1)
    for w in permutations(range(1,m+1)):
        t, u = rsk(w)
        k = len(t[0])
        counts[k] += 1
        if k < 3:
            continue
        tr, ta, h = project(t,m,k)
        ur, ua, h2 = project(u,m,k)
        assert h == h2
        g = inverse(ta,ua)
        v = tuple(range(m-1,m-h,-1)) + inverse(tr,ur)
        assert len(g)==m and lis(g)==2 and g[0]>g[1]
        assert len(v)==m-1 and lis(v)==k-1
        # g determines the two removed label sets and h; v determines
        # the residual tableau pair after stripping h-1 initial maxima.
        key = (g,v)
        assert key not in seen
        seen.add(key)
    rows[m] = counts
    assert len(seen) == sum(counts[3:])
    assert counts[2]-rows[m-1][2] == weak
    for k in range(3,m+1):
        assert counts[k] <= weak*rows[m-1][k-1]
    # At the other endpoint, a final entry of rank m-1 is impossible
    # in the nonfinal-maximum case when deleting the maximum lowers LIS:
    # replace the maximum in a longest subsequence by the final m-1.
    prev = rows[m-1]+[0]
    assert all(counts[k] <= (2*m-3)*prev[k]+prev[k-1] for k in range(1,m+1))
    assert counts[m-1] == (2*m-3)*prev[m-1]+prev[m-2]
    print("m",m,"distinct injection images",len(seen),"sharp all-degree cutoff",weak)

# All auxiliary permutations start with a descent; all Cat(m-1)
# permutations obtained by placing a new maximum second in a
# 123-avoiding permutation are 123-avoiding and start with an ascent.
# Hence the auxiliary codomain has size <= Cat(m)-Cat(m-1).
# That cutoff also exceeds 2m-3: T_3=3 and T_(m+1)/T_m
# = m(4m-2)/((m+2)(m-1)) >= 3 for m>=3.

m = n = 4
k, ell, d = 3, 4, 7
a = n
print("sharp uniform degree bound d>=3m-4; just below it at (4,4,7):",
      "increasing beta endpoint",a*rows[3][k]+(n+1-a)*rows[3][k-1]-rows[4][k],
      "full products",rows[3][2]*rows[5][5]+rows[3][3]*rows[5][4],
      2*rows[4][3]*rows[4][4])
```
