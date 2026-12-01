```python
from collections import defaultdict
from functools import cache
from math import comb, prod

# Independent computation from Definitions 2.4, 2.8 and 3.1.
# Z_ij counts rank-j extensions of one rank-i flat. Write (Z_y)_ij=y^(j-i) Z_ij.
# The sign-twisted reverse kernel is Z_{-x}^{-1} Z_{-1}, so A H*=Z_{-x},
# where A=(x Z_{-x}-Z_{-1})/(x-1). Normalize each off-diagonal H*_{ir}
# by (1+x)^(r-i-1), and use z=x/(1+x)^2.
def L(k):
    return [(-1)**b * comb(k-b,b) for b in range(k//2+1)]

def direct(r, D, W):
    # W_ij = D_i Z_ij / D_j; computes D_i times the normalized polynomial.
    g = {}
    for i in reversed(range(r)):
        k = r-i-1
        g[i] = [(-1)**k * D[i]*v for v in L(k)]
        for j in range(i+1,r):
            c = (-1)**(j-i+1)*W[i,j]
            for a,h in enumerate(L(j-i)):
                for b,v in enumerate(g[j]):
                    g[i][a+b] += c*h*v
    return g[0]

@cache
def gb(q,n,k):
    if k > n:
        return 0
    return prod(q**n-q**l for l in range(k)) // prod(q**k-q**l for l in range(k))

def directions(r,q,t):
    h = q+1-t
    W = {(i,j): gb(q,r-i,j-i) for i in range(r) for j in range(i+1,r)}
    for j in range(1,r):
        W[0,j] -= h*gb(q,r-1,j)-(h-1)*gb(q,r-2,j)
    return direct(r,[1]*r,W)

def deletion(q,Q,B):
    p = [q**i for i in range(7)]
    D = [prod(p[6]-p[l] for l in range(i,6)) for i in range(7)]
    W = {}
    for i in range(7):
        a = b = 1
        for j in range(i+1,7):
            a *= Q-p[j-1]
            if i==0:
                b *= B-p[j-1]
            W[i,j] = gb(q,6-i,j-i)*(a if i else a-b)
    return direct(7,D,W)

def probes(q,g):
    m = len(g)-1
    k = q if m==2 else q-1
    vals = [g[0], -sum(c*(-k)**i*3**(m-i) for i,c in enumerate(g))]
    if m==3:
        vals.append(sum(c*(-q)**i for i,c in enumerate(g)))
    return vals+[g[-1]]

def diff(xs):
    ans = []
    while xs:
        ans.append(xs[0])
        xs = [b-a for a,b in zip(xs,xs[1:])]
    return ans

def vector_diff(row):
    return list(zip(*(diff(list(col)) for col in zip(*row))))

seq = defaultdict(list)
def record(f,s,u,v,vals):
    for k,val in enumerate(vals):
        seq[f,s,u,v,k].append(val)

for q in range(2,85):
    for r in (6,7):
        for label,t in [('lo',2),('hi',q+1)]:
            g = directions(r,q,t)
            record(f'dir{r}',label,0,0,probes(q,g))
            if q==2 and t==2:
                print("direct gamma",r,q,t,g)
    if q==2:
        D = prod(2**6-2**l for l in range(6))
        g = deletion(q,2**8,2**7)
        assert all(c%D==0 for c in g)
        print("direct deletion gamma",q,8,7,[c//D for c in g])
    for s in range(6):
        row = [probes(q,deletion(q,q**7+v,q**s)) for v in range(7)]
        for v,vals in enumerate(vector_diff(row)):
            record('small_s',s,0,v,vals)
    grid = []
    for u in range(7):
        B = q**6+u
        grid.append(vector_diff([probes(q,deletion(q,q*B+v,B)) for v in range(7)]))
    for v in range(7):
        for u,vals in enumerate(vector_diff([row[v] for row in grid])):
            if u+v>6:
                assert not any(vals)
            else:
                record('large_s',6,u,v,vals)

stats = defaultdict(lambda: [0,0,None,0,None])
for (f,s,u,v,k),data in seq.items():
    co = diff(data)
    assert co[82] == 0
    a = stats[f,k]
    a[0] += sum(c<0 for c in co[:82])
    a[1] += sum(c>0 for c in co[:82])
    if u==v==0:
        a[2] = co[0] if a[2] is None else min(a[2],co[0])
    a[3] = max([a[3]]+[j for j,c in enumerate(co[:82]) if c])
    if a[4] is None:
        a[4] = next(((s,u,v,j,c) for j,c in enumerate(co[:82]) if c<0),None)
for (f,k),a in stats.items():
    print(f,k,"negative, positive, minimum base, max q-degree, first negative:",*a)
```
