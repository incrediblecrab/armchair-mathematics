```python
from functools import lru_cache
from math import isqrt, lcm
from collections import defaultdict
import sympy as sp
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, vstack

M = 10**8
Q = M*M

@lru_cache(None)
def inv(d):
    x = isqrt(Q//d)
    return x, x + (x*x*d != Q)

def h(d):
    return inv(d-1)[1]-inv(d)[0]

def bridge(t):
    d,r,l = t
    return l*M+(d-r-l)*inv(2)[1]

def contribution(t):
    d,r,l = t
    return h(d)*((r-1)*inv(3)[1]+bridge(t))

@lru_cache(None)
def allowed(t,u):
    z = t[0]*u[0]
    upper = contribution(t)+contribution(u)-M*inv(z)[0]
    if upper <= 0:
        return False
    if upper > 1000*M:
        return True  # retaining a pair is always safe
    def exact(v):
        d,r,l = v
        return (1/sp.sqrt(d-1)-1/sp.sqrt(d))*(
            (r-1)/sp.sqrt(3)+l+(d-r-l)/sp.sqrt(2))
    return bool(sp.simplify(exact(t)+exact(u)-1/sp.sqrt(z)) > 0)

def model(D):
    ts = [(d,r,l) for d in range(3,D+1) for r in [0,*range(2,d+1)]
          for l in range(1+min(1,d-r))]
    # f=0 on the induced path, f=1 off it.
    X = [(t,f) for t in ts for f in (0,1)]
    P = len(X)
    types = {t:i for i,t in enumerate(ts)}
    S = defaultdict(int)
    ports = [defaultdict(int) for _ in X]
    pathports = [defaultdict(int) for _ in ts]
    dsum = defaultdict(int)
    oriented = [defaultdict(int) for _ in ts]
    rows = []
    def add(row,b,scale=1):
        rows.append(({i:v for i,v in row.items() if v},b,scale))
    def vertex(fn):
        return {i:fn(*t,f) for i,(t,f) in enumerate(X)}
    def neg(A):
        return {i:-v for i,v in A.items()}
    def srow(A,b):
        row = neg(S)
        for i,v in A.items():
            row[i] = row.get(i,0)+Q*v
        add(row,Q*b,Q)

    a = M-inv(2)[0]
    S[P] = a*a
    for i,(t,f) in enumerate(X):
        d,r,l = t
        w = inv(2)[1]-inv(d)[0]
        S[i] = d*w*w+2*l*a*w
        ports[i][i] = -r
        if not f:
            pathports[types[t]][i] = -2
        dsum[i] = oriented[types[t]][i] = h(d)*r*bridge(t)

    N = P+1
    for i,(t,f) in enumerate(X):
        if not t[1]:
            continue
        for j in range(i+1):
            u,g = X[j]
            if not u[1] or not allowed(t,u):
                continue
            z = N
            N += 1
            d,e = t[0],u[0]
            removed = M*inv(d*e)[0]
            S[z] = -2*(inv(2)[0]-inv(d)[1])*(inv(2)[0]-inv(e)[1])
            dsum[z] = -removed
            for v,vv,other in ((i,t,u),(j,u,t)):
                ports[v][z] += 1
                if f==g==0:
                    pathports[types[vv]][z] += 1
                # Summing the changes over all deletions at vv counts each
                # reciprocal cyclic-neighbor degree exactly r_vv-1 times.
                own = h(vv[0])*(vv[1]-1)*inv(other[0])[1]
                dsum[z] += own
                oriented[types[vv]][z] += own + contribution(other)-removed

    for i,(t,f) in enumerate(X):
        if t[1]:
            add(ports[i],0)
            add(neg(ports[i]),0)
    for t,row in zip(ts,pathports):
        if t[1]:
            add(row,0)
    add({**vertex(lambda d,r,l,f:l),P:-1},0)
    add({**vertex(lambda d,r,l,f:r-d),P:1},0)
    add(vertex(lambda d,r,l,f:-int(d==D)),-1)
    add({**vertex(lambda d,r,l,f:2-d),P:1},-26)
    add({**vertex(lambda d,r,l,f:-d),P:-1},-72)
    Z = lcm(*range(1,D+2))
    add({**vertex(lambda d,r,l,f:Z*(d-r)-2*Z//(r+1)),P:-Z},-2*Z,2*Z)
    srow({P:1},2)
    srow({},2-D)

    # In a nonbridge component the intersection with any simple path is
    # contiguous: leaving then returning would traverse a bridge twice.
    # Since all nonbridges are direct, that intersection is induced here.
    # Consequently sum_off max(r-1,0) >= c, summed over these components.
    add({**vertex(lambda d,r,l,f:d-2-2*f*max(r-1,0)),P:-1},-2)

    # The paper gives an induced path with >=2rad-1 vertices, hence the
    # number off it is < S+1 in a violation. At most two pendant chains
    # meet the path beyond their support. A subdivided one contains at
    # least two countable vertices (leaf and its degree-two neighbor).
    for nleaf,discount,direct in [(0,0,0),(1,2,0),(2,4,1)]:
        srow({**vertex(lambda d,r,l,f:f-direct*l),P:nleaf},1+discount)

    cut = len(rows)
    add(neg(dsum),0,Q)
    for t,row in zip(ts,oriented):
        if t[1]:
            add(neg(row),0,Q)
    return N,rows,cut

def certify(N,rows):
    I,J,V = [],[],[]
    for i,(row,b,unit) in enumerate(rows):
        for j,v in row.items():
            I.append(j); J.append(i); V.append(-v/unit)
    A = coo_matrix((V,(I,J)),shape=(N,len(rows))).tocsr()
    A = vstack([A,np.array([[b/unit for row,b,unit in rows]])],format="csr")
    res = linprog(np.ones(len(rows)),A_ub=A,b_ub=-np.ones(N+1),
                  bounds=(0,None),method="highs")
    if res.x is None:
        return None
    scale = lcm(*(unit for _,_,unit in rows))
    Y = [max(0,round(float(x)*10**10)) for x in res.x]
    check = [0]*N
    rhs = 0
    for y,(row,b,unit) in zip(Y,rows):
        if not y:
            continue
        mul = y*(scale//unit)
        rhs += mul*b
        for j,v in row.items():
            check[j] += mul*v
    if rhs>=0 or min(check)<0:
        return None
    return (sum(y>0 for y in Y),min(check),rhs,scale*10**10)

for D in range(8,13):
    N,rows,cut = model(D)
    label = "path split + individual deletion filter"
    cert = certify(N,rows[:cut])
    if cert is None:
        label += " + summed deletion filters"
        cert = certify(N,rows)
    print("Delta",D,"variables",N,
          (label,"exact (support,min yA,yb,common denominator)",cert)
          if cert else "not excluded by verified certificate",flush=True)
```
