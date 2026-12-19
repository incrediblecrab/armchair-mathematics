```python
from fractions import Fraction as R
from itertools import combinations
from math import comb, factorial

def boundary_counts(s):
    h = len(s)
    end = [a-1 for a in reversed(s)]
    full = (1 << h)-1
    d = sum(s)
    edges = [[(j, mask ^ (1 << j), (-1)**((mask >> (j+1)).bit_count()))
              for j in range(h) if mask & (1 << j)] for mask in range(full+1)]

    def row(z, x):
        return [comb(z-p+l-x, l-x) if z >= p and l >= x else 0
                for p,l in enumerate(end)]

    def extend(mask, b, D):
        return sum(sign*b[j]*D[smaller] for j,smaller,sign in edges[mask])

    # D[mask] sums path determinants over free starts at heights 0,...,z-1.
    D = [1]+[0]*full
    G,F,Q = [0],[0],[0]
    for z in range(d+h):
        b = row(z,0)
        E = [v+extend(mask,b,D) for mask,v in enumerate(D)]
        t = z-h+2
        if t >= 1:
            G.append(E[full])
            F.append(extend(full,row(z,2),D))
            # The first and second rows start at (1,z) and (0,z-1).
            lower = row(z-1,0)
            q = sum(sign*row1*extend(smaller,lower,previous)
                    for (j,smaller,sign),row1 in
                    ((edge,row(z,1)[edge[0]]) for edge in edges[full]))
            Q.append(q)
        previous,D = D,E
    return G,F,Q

def strict(v,d):
    v = v[:d+1]
    c = []
    while v:
        c.append(v[0])
        v = [b-a for a,b in zip(v,v[1:])]
    return c

def polynomial(v,d):
    c = strict(v,d)
    den = factorial(d)
    p = []
    for k in range(d,-1,-1):
        p = [a-k*b for a,b in zip([0]+p,p+[0])]
        p[0] += c[k]*(den//factorial(k))
    assert sum(p)==den
    return p,den

def deriv(poly,x):
    p,den = poly
    v = 0
    for j in range(len(p)-1,0,-1):
        v = x*v+j*p[j]
    return R(v,den)

def check(s):
    G,F,Q = boundary_counts(s)
    d = sum(s)-3
    assert all(F[t]+Q[t-1] == G[t]-3*G[t-1]+3*G[t-2]-G[t-3]
               for t in range(3,len(G)))
    pg,pf,pq = polynomial(G,d+3),polynomial(F,d),polynomial(Q,d)
    T = sum((-1)**i*comb(3,i)*deriv(pg,-i) for i in range(4))
    A,L = deriv(pq,-1),deriv(pf,0)
    assert T-A==L and T>0
    assert all(v>0 for v in pf[0][1:]),s
    return (s,T,A,L,A/T,F[2],F[3])

seed = check((11,9,7,5,3,1))
print("independent seed (lambda,T,A,L,A/T,F(2),F(3)):",seed,flush=True)
rows = [check((a,b,c,6,4,1)) for c,b,a in combinations(range(8,19),3)]
print("auxiliary derivative counts negative/zero/positive:",
      [sum((v[2]>0)-(v[2]<0)==sign for v in rows) for sign in (-1,0,1)])
print("minimum linear coefficient:",min(rows,key=lambda v:v[3]))
print("minimum and maximum signed ratios:",
      min(rows,key=lambda v:v[4]),max(rows,key=lambda v:v[4]))
print("shapes and strictly positive nonconstant coefficients:",
      len(rows),sum(sum(v[0])-3 for v in rows))
```
