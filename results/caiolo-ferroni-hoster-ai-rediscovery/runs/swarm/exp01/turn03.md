```python
from itertools import product
from functools import cache
from math import comb
from fractions import Fraction

T = [(0,0,0),(1,1,0),(1,1,1),(2,2,0),(2,2,1),
     (3,3,0),(3,3,1),(3,4,0),(3,4,1),(4,None,1)]

def cap(q):
    return (q-1)*(q-2)//6, (q-1)*(q-2)*(q-4)//24

@cache
def down(q,u,v):
    counts = (1,q-1,1,comb(q-1,2),q-1,comb(q-1,3)-u-4*v,
              comb(q-1,2)-3*u,v,u,1)
    rows = []
    for i,(r,n,b) in enumerate(T):
        row = []
        for j,(s,m,c) in enumerate(T):
            if i == 9:
                w = counts[j]
            elif i == j:
                w = 1
            elif s < r and c <= b and 0 <= m-c <= n-b:
                w = comb(n-b,m-c)
            else:
                w = 0
            if w:
                row.append((j,w))
        rows.append(row)
    return rows

@cache
def gamma(A,B,delete):
    da,db = down(*A),down(*B)
    states = sorted((r+s-b,i,j) for i,(r,n,b) in enumerate(T)
                    for j,(s,m,c) in enumerate(T) if b == c and
                    (not delete or not b or i == 8 or j == 8 or
                     (i == 9 and A[0] > 4) or (j == 9 and B[0] > 4)))
    aug = {(0,0):(1,)}
    for r,i,j in states[1:]:
        sums = [[0]*(k+1) for k in range(r)]
        for k,a in da[i]:
            for l,b in db[j]:
                p = aug.get((k,l))
                if p is not None:
                    row = sums[len(p)-1]
                    for t,v in enumerate(p):
                        row[t] += a*b*v
        f = [0]*(r+1)
        for k,row in enumerate(sums):
            d = r-k
            for t,v in enumerate(row):
                w = v if d%2 else -v
                for m in range(d+1):
                    f[t+m] += w
        aug[i,j] = tuple(f)
    h = f[:]
    for k,row in enumerate(sums):
        for t,v in enumerate(row):
            h[7-k+t] += (-1)**(7-k)*v
    g = []
    for j in range(4):
        g.append(h[j]-sum(v*comb(6-2*i,j-i) for i,v in enumerate(g)))
    assert h == [sum(v*comb(6-2*i,k-i) for i,v in enumerate(g)
                     if 0 <= k-i <= 6-2*i) for k in range(8)]
    return tuple(g)

# Use only actual binary affine-space sizes for the interpolation certificate.
nodes = (8,16,32,64)
V = tuple(product(range(2),repeat=2))
def corner(q,v):
    u,w = cap(q)
    return (q,u*v[0],w*v[1])

# Normalized Newton basis N_i(q) = prod_{j<i}(q-nodes[j])/(nodes[i]-nodes[j]).
# Every N_i is nonnegative on the allowed powers of two >= 8.
E = ((1,0,0,0),(-1,1,0,0),(2,-3,1,0),(-8,14,-7,1))
def newton(q):
    out = []
    for i,x in enumerate(nodes):
        v = Fraction(1)
        for y in nodes[:i]:
            v *= Fraction(q-y,x-y)
        out.append(v)
    return out

def signs(g):
    a,b,c,d = g
    return (a,d,a-b+c-d,-216*a+36*b-6*c+d)

for delete in (False,True):
    rays = {}
    free = {}
    for a,b,i,j in product(V,V,range(4),range(4)):
        rays[a,b,i,j] = tuple(sum(E[i][k]*E[j][l]*
                                  gamma(corner(nodes[k],a),corner(nodes[l],b),delete)[t]
                                  for k in range(i+1) for l in range(j+1))
                              for t in range(4))
    for b,j in product(V,range(4)):
        free[b,j] = tuple(sum(E[j][k]*gamma((4,0,0),corner(nodes[k],b),delete)[t]
                              for k in range(j+1)) for t in range(4))
    for label,vec in (("both >=8",rays),("one free4",free)):
        vals = [signs(g) for g in vec.values()]
        minima = tuple(map(min,zip(*vals)))
        print("delete, sides, count, minima (G0,G3,G(-1),-216G(-1/6)):",
              delete,label,len(vals),minima)
        assert min(minima) > 0

    # Check extrapolation and density interpolation together at unequal sizes.
    A,B = (128,911,40000),(256,1234,100007)
    def weights(side):
        q,u,v = side
        c,d = cap(q)
        s,t = Fraction(u,c),Fraction(v,d)
        return {(i,j):(s if i else 1-s)*(t if j else 1-t) for i,j in V}
    wa,wb = weights(A),weights(B)
    na,nb = newton(A[0]),newton(B[0])
    pred = tuple(sum(wa[a]*wb[b]*na[i]*nb[j]*g[t] for (a,b,i,j),g in rays.items())
                 for t in range(4))
    assert pred == gamma(A,B,delete)
    print("128 x 256 interior G:",gamma(A,B,delete))
    print("8 x 16 audit G:",gamma((8,4,3),(16,35,105),delete))
```
