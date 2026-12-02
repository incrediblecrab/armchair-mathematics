```python
from functools import cache
from itertools import product
from math import comb
from sympy import ZZ
from sympy.polys.rings import ring

R, u, v = ring("u,v", ZZ)
zero, one = R.zero, R.one

def direct(h, a, b, r, delete):
    # Shift before doing arithmetic: the result is in Z[u,v], q=2+u.
    fields = (2+u, 2+v if h == 1 else 2+u)

    @cache
    def gb(n, k, f):
        if k == 0 or k == n:
            return one
        return gb(n-1, k-1, f) + fields[f]**k * gb(n-1, k, f)

    top = (h, a-h, b-h)
    types = sorted((p for p in product(*(range(n+1) for n in top))
                    if sum(p) < r and not (delete and p == (1,0,0))),
                   key=lambda p: (sum(p), p)) + [top]
    rank = [sum(p) for p in types[:-1]] + [r]
    mu, H = [], []
    for i, (W,U,V) in enumerate(types):
        Z = {}
        for j, (w,m,n) in enumerate(types[:i+1]):
            if w <= W and m <= U and n <= V:
                Z[j] = (gb(W,w,0)*gb(U,m,0)*gb(V,n,1)
                        * fields[0]**((W-w)*m)*fields[1]**((W-w)*n))

        # Inverse of the subflat-count matrix, i.e. the type sums of mu.
        row = {i: one}
        for k, count in Z.items():
            if k != i:
                for j, c in mu[k].items():
                    row[j] = row.get(j, zero) - count*c
        mu.append(row)

        # Coefficient arrays of chi^rev for each proper lower type j,
        # summed over j-flats below this fixed i-flat.
        rev = {}
        for k, count in Z.items():
            for j, c in mu[k].items():
                if j == i:
                    continue
                if j not in rev:
                    rev[j] = [zero]*(rank[i]-rank[j]+1)
                e = rank[k]-rank[j]
                rev[j][e] = rev[j][e] + count*c

        if i == 0:
            H.append([one])
            continue
        p = [zero]*rank[i]
        for j, c in rev.items():
            gap = rank[i]-rank[j]
            tail = zero
            for e in range(gap-1, -1, -1):
                tail = tail + c[e+1]
                # Signed tail is [x^e] ((chi^rev)^sgn)/(x-1).
                f = -tail if gap % 2 else tail
                for l, z in enumerate(H[j]):
                    p[e+l] = p[e+l] + f*z
            assert not (tail+c[0])
        H.append(p)

    rem = H[-1][:]
    g = []
    for j in range((r-1)//2+1):
        c = rem[j]
        g.append(c)
        for k in range(r-2*j):
            rem[j+k] = rem[j+k] - c*comb(r-1-2*j,k)
    assert not any(rem)
    if len(g) == 3:
        A,B,C = g
        D = B**2-4*A*C
    else:
        A,B,C,E = g
        D = B**2*C**2-4*A*C**3-4*B**3*E-27*A**2*E**2+18*A*B*C*E
    return g,D

for name,args in [
    ("point 3,4",(1,3,4,6,False)),
    ("point 4,4",(1,4,4,7,False)),
    ("point 4,4 truncated",(1,4,4,6,False)),
    ("point 4,4 deleted",(1,4,4,7,True)),
    ("line 5,5 truncated",(2,5,5,7,False)),
]:
    g,D = direct(*args)
    print(name, flush=True)
    print("  gamma constants:", [int(p.get((0,0),0)) for p in g])
    print("  gamma (nonzero coefficients, least coefficient):",
          [(len(p), int(min(p.values()))) for p in g])
    print("  discriminant (bidegree, constant, support size, least coefficient):",
          (tuple(max(m[j] for m in D) for j in range(2)),
           int(D.get((0,0),0)), len(D), int(min(D.values()))), flush=True)
```
