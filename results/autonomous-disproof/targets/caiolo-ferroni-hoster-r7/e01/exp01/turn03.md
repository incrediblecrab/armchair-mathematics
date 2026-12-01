```python
from math import comb
from functools import cache

@cache
def stable_rows(n):
    # Rows indexed by first letter minus one: unrestricted stable descents,
    # and stable descents with the first position forbidden.
    if n == 1:
        return ((1,),), ((1,),)
    full, restricted = stable_rows(n-1)
    D = n//2
    new_full, new_restricted = [], []
    for k in range(n):
        a = [0]*(D+1)
        for row in full[k:]:
            for i, v in enumerate(row):
                a[i] += v
        new_restricted.append(tuple(a))
        for row in restricted[:k]:
            for i, v in enumerate(row):
                if v:
                    a[i+1] += v
        new_full.append(tuple(a))
    return tuple(new_full), tuple(new_restricted)

def weights(r, q, m):
    d = r-1
    def prefix(n, j):
        # Counts d-subsets not containing all of a distinguished (j+1)-set.
        return comb(n,d) - comb(n-j-1,d-j-1)
    return [prefix(q*q,j)-m*prefix(q,j) for j in range(d)]

def gamma_from_weights(r, w):
    rows = stable_rows(r-1)[0]
    return [sum(c*row[i] for c,row in zip(w,rows))
            for i in range(len(rows[0]))]

def incidence_data(r, q, m):
    # Z[i,j] counts flats of type j below one flat of type i.
    # Types: sizes 0,...,r-2, ordinary hyperplane, graph hyperplane, top.
    n = q*q
    N = r+2
    rank = list(range(r)) + [r-1,r]
    Z = [[int(i == j) for j in range(N)] for i in range(N)]
    for i in range(r):
        for j in range(i):
            Z[i][j] = comb(i,j)
    for j in range(r-1):
        Z[r][j] = comb(q,j)
        Z[-1][j] = comb(n,j)
    Z[-1][r-1] = comb(n,r-1)-m*comb(q,r-1)
    Z[-1][r] = m
    mu = [[int(i == j) for j in range(N)] for i in range(N)]
    for i in range(N):
        for j in range(i):
            mu[i][j] = -sum(Z[i][k]*mu[k][j] for k in range(j,i))
    return rank, Z, mu

def dual_from_definitions(data, x):
    # Aggregating by lower flat type reverses convolution order:
    # [chi^rev] = [zeta] [mu^rev].
    rank,Z,mu = data
    h = [1]
    for i in range(1,len(rank)):
        v = 0
        for j in range(i):
            a = sum(Z[i][k]*mu[k][j]*x**(rank[k]-rank[j])
                    for k in range(j,i+1))
            b, rem = divmod((-1)**(rank[i]-rank[j])*a, x-1)
            assert rem == 0
            v += b*h[j]
        h.append(v)
    return h[-1]

tests = 0
for r in range(6,19):
    for q in (7,11,13,17,19,23,29,101):
        if q < r:
            continue
        M = q**(r-1)
        for m in {1, M//2, M}:
            w = weights(r,q,m)
            assert min(w) > 0
            g = gamma_from_weights(r,w)
            data = incidence_data(r,q,m)
            for x in range(2,r+2):  # r exact values determine degree <= r-1
                assert dual_from_definitions(data,x) == sum(
                    a*x**i*(1+x)**(r-1-2*i) for i,a in enumerate(g))
            tests += 1
            if (r,q,m) == (6,7,7**5):
                print("full stable-descent rows (ascending):",stable_rows(5)[0])
                print("weights at maximum density:",w)
                print("gamma (ascending):",g)
print("exact polynomial identities checked against Definitions 2.4, 2.8, 3.1:",tests)
```
