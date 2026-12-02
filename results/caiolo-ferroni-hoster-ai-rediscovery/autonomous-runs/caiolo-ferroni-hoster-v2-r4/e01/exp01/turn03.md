```python
from math import comb
from itertools import permutations
from fractions import Fraction

def gamma(a, q, n):
    G = [[1]]
    for s in range(1, a+1):
        p = G[-1]
        G.append([1] + [p[b-1] + q**b*p[b] for b in range(1,s)] + [1])
    h = {(a,2): [1]}
    for i in range(a,-1,-1):
        for j in range(2,-1,-1):
            D = a+2-i-j
            if not D:
                continue
            row = [0]*D + [(-1)**D]
            for I in range(i,a+1):
                for J in range(j,3):
                    d = I-i+J-j
                    if not d:
                        continue
                    v = (-1)**(d+1)*G[a-i][I-i]*(n if (j,J)==(0,1) else 1)
                    for e,c in enumerate(h[I,J]):
                        vc = v*c
                        for b in range(d+1):
                            row[e+b] += vc
            assert row[-1] == 0 and row[:-1] == row[-2::-1]
            h[i,j] = row[:-1]
    H = h[0,0]
    m = (a+1)//2
    g = []
    for j in range(m+1):
        g.append(H[j]-sum(g[s]*comb(2*m-2*s,j-s) for s in range(j)))
    assert g[0] == q**comb(a,2)*(n-1)
    return g, H

perms = {t: [(p,(-1)**sum(p[i]>p[j] for i in range(t) for j in range(i+1,t)))
              for p in permutations(range(t))] for t in range(1,5)}

def scaled_minors(g):
    m = len(g)-1
    A = g[0]
    c = [1] + [g[i]*A**(i-1) for i in range(1,m+1)]
    s = [m]
    for k in range(1,2*m-1):
        s.append(-sum(c[j]*s[k-j] for j in range(1,min(k,m+1)))
                 -(k*c[k] if k <= m else 0))
    ds = []
    for t in range(1,m+1):
        d = 0
        for p,v in perms[t]:
            for i,j in enumerate(p):
                v *= s[i+j]
            d += v
        ds.append(d)
    return ds

def differences(values):
    out = []
    while values:
        out.append(values[0])
        values = [b-a for a,b in zip(values,values[1:])]
    return out

for a in (7,5):
    m = (a+1)//2
    L = comb(a,2)
    # g_i has q-degree <= L (Gaussian step degree (I-i)(a-I)),
    # and n-degree <= 1 (a chain can take the 0->1 line step only once).
    # D_t = A^(t(t-1)) times the ordinary leading Hermite minor.
    # It is polynomial, homogeneous of degree t(t-1) in the g_i.
    weights = [1]*(m+1) + [t*(t-1) for t in range(1,m+1)]
    grids = [[] for _ in weights]
    for q in range(2, 3+L*max(weights)):
        u,_ = gamma(a,q,2)
        v,_ = gamma(a,q,3)
        rows = [[] for _ in weights]
        for w in range(max(weights)+1):
            g = [b+w*(c-b) for b,c in zip(u,v)]
            ds = scaled_minors(g)
            if any(d < 0 for d in ds):
                from sympy import factorint
                if len(factorint(q)) == 1:
                    n = 2+w
                    t = next(t for t,d in enumerate(ds,1) if d < 0)
                    print("COUNTEREXAMPLE a,q,n =", (a,q,n), "H* ascending =", gamma(a,q,n)[1],
                          "R descending =", g, "Hermite indices =", tuple(range(t)),
                          "minor =", Fraction(ds[t-1],g[0]**(t*(t-1))), flush=True)
                    raise SystemExit
            for row,val in zip(rows,g+ds):
                row.append(val)
        for grid,row,e in zip(grids,rows,weights):
            if q <= 2+L*e:
                grid.append(differences(row[:e+1]))
    print("a =", a, "Newton basis binom(q-2,i)*binom(n-2,j);",
          "columns: name, degree bounds (i,j), negative count, nonzero count,"
          " minimum nonzero coefficient, coefficient (0,0)", flush=True)
    for k,(grid,e) in enumerate(zip(grids,weights)):
        cols = [differences(list(col)) for col in zip(*grid)]
        nz = [v for col in cols for v in col if v]
        print(("g"+str(k) if k <= m else "D"+str(k-m)),
              (L*e,e),sum(v<0 for v in nz),len(nz),min(nz),grid[0][0], flush=True)
```
