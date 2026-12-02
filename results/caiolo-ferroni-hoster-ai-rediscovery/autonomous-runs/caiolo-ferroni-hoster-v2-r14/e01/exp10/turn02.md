```python
from math import comb
from fractions import Fraction
from itertools import accumulate
import sympy as sp

# Multiply by c*(1+x+...+x^(w-1)) and accumulate, using integer coefficients.
def add(out, p, w, c):
    v = 0
    for i in range(len(p)+w-1):
        v += (p[i] if i<len(p) else 0) - (p[i-w] if i>=w else 0)
        out[i] += c*v

def gamma(p):
    d = len(p)-1
    q = p[:]
    g = []
    for j in range(d//2+1):
        a = q[j]
        g.append(a)
        for k in range(d-2*j+1):
            q[k+j] -= a*comb(d-2*j,k)
    assert not any(q)
    return g

def sign(k):
    return (-1)**(k%2)

R = 32
# B[k] = F* of a Boolean rank-k flat, by Proposition 4.6.
B = [[1]]
for k in range(1,R):
    p = [0]*(k+1)
    for i in range(k):
        add(p,B[i],k-i+1,sign(k-i+1)*comb(k,i))
    B.append(p)

# P[j][k] = coefficient of e_k in F* of a flat containing p and j full legs.
# Its strict subflats are partial transversals and p-flats on smaller supports.
P = []
for j in range(R-1):
    row = []
    for k in range(j+1):
        p = [0]*(j+2)
        add(p,B[k],j-k+2,sign(j-k+2))
        for a in range(k,j):
            add(p,P[a][k],j-a+1,sign(j-a+1)*comb(j-k,a-k))
        row.append(p)
    P.append(row)

def columns(r):
    # Combining Props. 4.6 and 4.7: for each strict subflat of corank d,
    # H* receives (-1)^(d+1)*(1+...+x^(d-1))*F* of that subflat.
    M = []
    for k in range(r):
        p = [0]*r
        add(p,B[k],r-k,sign(r-k+1))
        for a in range(k,r-1):
            add(p,P[a][k],r-a-1,sign(r-a)*comb(r-k,a-k))
        M.append(gamma(p))
    # Replace r Boolean hyperplanes by one U(r-1,r) hyperplane.
    loss = [r*a for a in B[r-1]]
    for k in range(r-1):
        add(loss,B[k],r-k,-sign(r-k)*comb(r,k))
    return M,gamma(loss)

def cone(r,M,L):
    # r*g = sum_j e_j(ns-2)*Q_j + (e_(r-1)(ns)-r*Z)*L.
    # The last weight is nonnegative by deleting each transversal coordinate.
    Q = []
    for j in range(r):
        w = [comb(r-j,k-j)*2**(k-j) for k in range(j,r)]
        Q.append([r*sum(w[k-j]*M[k][i] for k in range(j,r))-w[-1]*L[i]
                  for i in range(len(L))])
    return Q+[L]

def separators(Q,r):
    m = len(Q[0])-1
    assert all(g[0]>0 and g[-1]>0 for g in Q)
    for subdivisions in (8,32):
        points = []
        want = sign(m-1)
        for exponent in range(r,-2*r-1,-1):
            for j in range(subdivisions-1,-1,-1):
                p = -((subdivisions+j) << max(0,exponent))
                q = subdivisions << max(0,-exponent)
                weights = [p**k*q**(m-k) for k in range(m+1)]
                if all(want*sum(a*b for a,b in zip(g,weights))>0 for g in Q):
                    points.append(Fraction(p,q))
                    want *= -1
                    if len(points)==m-1:
                        return points
    return None

def sample(r,M,L):
    ns = [2+i%4 for i in range(r)]
    e = [1]+[0]*r
    z = [1]
    for n in ns:
        for i in range(r,0,-1):
            e[i] += n*e[i-1]
        z = list(accumulate((z[i] if i<len(z) else 0)-(z[i-n] if i>=n else 0)
                            for i in range(len(z)+n-1)))
    t = (len(z)-1)//2
    g = [sum(e[k]*M[k][i] for k in range(r))-z[t]*l for i,l in enumerate(L)]
    poly = sp.Poly.from_list(g[::-1],sp.Symbol('y'),domain=sp.ZZ)
    return t,z[t],poly.count_roots(-sp.oo,0),poly.degree(),g

passed = []
for r in range(6,R+1):
    M,L = columns(r)
    if r==6:
        assert M==[[0,5,75],[0,4,16],[0,3,3],[0,2,8],[0,0,0],[1,26,43]]
        assert L==[1,52,136]
    pts = separators(cone(r,M,L),r)
    if pts is not None:
        passed.append(r)
        if r in (7,9,16,32):
            print("common strict separators, rank",r,":",*[str(v) for v in pts],flush=True)
    else:
        print("no cone certificate on grid, rank",r,flush=True)
    if r in (7,8,9,12,16,20,24) or pts is None:
        t,z,nroots,d,g = sample(r,M,L)
        print("attainable central shift; rank,t,Z,negative Sturm count,degree:",
              (r,t,z,nroots,d), "gamma:" if r==7 or nroots!=d else "",
              g if r==7 or nroots!=d else "",flush=True)
        if nroots!=d:
            print("square-free factors:",sp.Poly.from_list(g[::-1],sp.Symbol('y')).sqf_list())
print("all leg sizes and all shifts certified at ranks:",passed)
```
