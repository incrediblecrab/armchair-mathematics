```python
from math import comb, prod
from collections import Counter
import sympy as sp

def signed_transfer(m):
    p = 2*m
    # Expand W(a,b) in binom(a,i) instead of a**i to keep N integral.
    C = [[] for _ in range(p+1)]
    for b in range(2*p+1):
        col = [comb(m*a+(m+1)*b+p, p) for a in range(p+1)]
        for row in C:
            row.append(col[0])
            col = [v-u for u,v in zip(col,col[1:])]
    weights = []
    for e in range(2*p+1):
        sums = [1]
        for k in range(1,e+1):
            sums.append(sums[-1]+comb(e+1,k))
        weights.append([(-1)**b*sums[e-b] for b in range(e+1)])
    def entry(i,j):
        e = p-i+j
        return (-1)**m * sum(weights[e][b]*comb(b,j)*C[i][b]
                             for b in range(j,e+1))
    return sp.Matrix([[entry(i,j) for j in range(p+1)] for i in range(p+1)])

def power_traces(A, limit):
    c = list(map(int,A.charpoly().all_coeffs()))
    n = len(c)-1
    traces = [n]
    for r in range(1,limit+1):
        x = r*c[r] if r<=n else 0
        x += sum(c[k]*traces[r-k] for k in range(1,min(n,r-1)+1))
        traces.append(-x)
    return traces

def compositions(k,r):
    if r==1:
        yield (k,)
    else:
        for a in range(k+1):
            for tail in compositions(k-a,r-1):
                yield (a,)+tail

def direct_gamma(m,r):
    p = 2*m
    s = p*r
    D = (p+1)*r
    W = [[comb(m*a+(m+1)*b+p,p) for b in range(s+1)] for a in range(s+1)]
    L = [sum(prod(W[z[i-1]][z[i]] for i in range(r)) for z in compositions(k,r))
         for k in range(s+1)]
    h = [sum((-1)**j*comb(D,j)*L[k-j] for j in range(k+1)) for k in range(s+1)]
    assert h==h[::-1] and h[0]==1
    g = []
    for k in range(s//2+1):
        g.append(h[k]-sum(g[j]*comb(s-2*j,k-j) for j in range(k)))
    assert h == [sum(g[j]*comb(s-2*j,k-j) for j in range(min(k,s-k)+1))
                 for k in range(s+1)]
    return g

T = {}
for m in range(4,17):
    T[m] = power_traces(signed_transfer(m),120)
    vals = T[m][3:]
    print("m",m,"top signs r=3..120",dict(Counter((x>0)-(x<0) for x in vals)),
          "strictly increasing",all(a<b for a,b in zip(vals,vals[1:])),
          "top(r=3)",vals[0],flush=True)

for m,r in [(4,3),(4,4),(5,3),(5,4),(6,3),(6,4),(8,3),(12,3),(16,3)]:
    g = direct_gamma(m,r)
    assert g[-1]==T[m][r]
    print("direct", (m,r), "positive",sum(x>0 for x in g),"of",len(g),
          "gamma",g if (m,r)==(4,3) else (g[0],g[1],g[-1]),flush=True)
```
