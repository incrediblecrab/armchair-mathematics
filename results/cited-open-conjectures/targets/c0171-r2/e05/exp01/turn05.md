```python
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
from collections import Counter
import sympy as sp
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, vstack

# Test the deletion-reduced kernel for all sizes at fixed maximum degree.
# A type (d,r,l) has r incident nonbridges and l direct leaf neighbors.
# The LP is only a way to find certificates: no floating-point feasibility
# or infeasibility decision is reported as an exclusion.
M = 10**8
Q = M*M

@lru_cache(None)
def inv(d):
    x = isqrt(Q//d)
    return x, x + (x*x*d != Q)

a = M-inv(2)[0]
def w(d):
    return inv(2)[0]-inv(d)[1], inv(2)[1]-inv(d)[0]

@lru_cache(None)
def contribution(t):
    d,r,l = t
    lo = (inv(d-1)[0]-inv(d)[1])*((r-1)*inv(3)[0]+l*M+(d-r-l)*inv(2)[0])
    hi = (inv(d-1)[1]-inv(d)[0])*((r-1)*inv(3)[1]+l*M+(d-r-l)*inv(2)[1])
    return lo,hi

@lru_cache(None)
def allowed(t,u):
    # Upper bound on deletion change: each other cyclic neighbor has
    # degree >=3, each other nonleaf bridge neighbor degree >=2.
    z = t[0]*u[0]
    hi = contribution(t)[1]+contribution(u)[1]-M*inv(z)[0]
    if hi <= 0:
        return False
    if contribution(t)[0]+contribution(u)[0]-M*inv(z)[1] > 0:
        return True
    def exact(v):
        d,r,l = v
        return (1/sp.sqrt(d-1)-1/sp.sqrt(d))*(
            (r-1)/sp.sqrt(3)+l+(d-r-l)/sp.sqrt(2))
    expr = sp.simplify(exact(t)+exact(u)-1/sp.sqrt(z))
    return bool(expr > 0)

def model(D):
    types = [(d,r,l) for d in range(3,D+1) for r in [0,*range(2,d+1)]
             for l in range(1+min(1,d-r))]
    B = len(types)
    P = B
    edges = [(i,j) for i,t in enumerate(types) if t[1]
             for j in range(i+1) if types[j][1] and allowed(t,types[j])]
    N = B+1+len(edges)
    rows, rhs = [], []
    def add(row,b):
        rows.append({j:F(v) for j,v in row.items() if v})
        rhs.append(F(b))
    def diff(row,other):
        out = Counter(row)
        out.subtract(other)
        return dict(out)

    ports = [{i:-r} for i,(d,r,l) in enumerate(types)]
    # An upper bound for S by expansion about 1/sqrt(2). Ignoring the
    # negative corrections on direct branch bridges only increases it.
    S = {i:F(d*w(d)[1]**2+2*l*a*w(d)[1],Q)
         for i,(d,r,l) in enumerate(types)}
    S[P] = F(a*a,Q)
    for h,(i,j) in enumerate(edges,B+1):
        for v in (i,j):
            ports[v][h] = ports[v].get(h,0)+1
        S[h] = F(-2*w(types[i][0])[0]*w(types[j][0])[0],Q)
    for i,(_,r,_) in enumerate(types):
        if r:
            add(ports[i],0)
            add({j:-v for j,v in ports[i].items()},0)
    add({**{i:l for i,(d,r,l) in enumerate(types)},P:-1},0)
    add({**{i:r-d for i,(d,r,l) in enumerate(types)},P:1},0)
    add({i:-1 for i,(d,r,l) in enumerate(types) if d==D},-1)
    # c=1+(sum(d-2)-p)/2 >=14 and 2k=sum(d)+p >=72.
    add({**{i:2-d for i,(d,r,l) in enumerate(types)},P:1},-26)
    add({**{i:-d for i,(d,r,l) in enumerate(types)},P:-1},-72)

    # Deleting branch bridges leaves 1+(sum(d-r)-p)/2 components.
    # A vertex of cyclic degree r is in a component of size >=r+1.
    add({**{i:F(d-r,2)-F(1,r+1) for i,(d,r,l) in enumerate(types)},
         P:F(-1,2)},-1)
    add(diff({P:1},S),2)
    add(diff({},S),2-D)
    leaf_rows = len(rows)

    # Optional stronger pruning for precisely the same deletion model.
    # The induced-path theorem quoted in the paper supplies a path on
    # >=2rad-1 vertices. With t vertices off it, c+t edges lie off its
    # edge set, so c <= sum_off(d-1). At least max(0,p-2) off-path
    # vertices are leaves. Thus n-2rad >= c/(D-1)+max(0,p-2)-1.
    rank = {i:F(d-2,2*(D-1)) for i,(d,r,l) in enumerate(types)}
    rank[P] = F(-1,2*(D-1))
    add(diff(rank,S),1-F(1,D-1))
    rank[P] += 1
    add(diff(rank,S),3-F(1,D-1))
    return N,rows,rhs,leaf_rows,len(edges)

def certificate(N,rows,rhs):
    # For primal A*x<=b, x>=0, any y>=0, y*A>=0, y*b<0 is exact
    # infeasibility. Seek an interior certificate to simplify recovery.
    I,J,V = [],[],[]
    for i,row in enumerate(rows):
        for j,v in row.items():
            I.append(j); J.append(i); V.append(-float(v))
    A = coo_matrix((V,(I,J)),shape=(N,len(rows))).tocsr()
    A = vstack([A,np.array([float(v) for v in rhs])[None,:]],format="csr")
    result = linprog(np.ones(len(rows)),A_ub=A,b_ub=-np.ones(N+1),
                     bounds=(0,None),method="highs")
    if result.x is None:
        return None
    y = [F(str(max(0.,v))) for v in result.x]
    check = [F(0)]*N
    for z,row in zip(y,rows):
        if z:
            for j,v in row.items():
                check[j] += z*v
    bdot = sum(z*b for z,b in zip(y,rhs))
    if min(check)<0 or bdot>=0:
        return None
    return (sum(bool(z) for z in y), min(check)>=F(99,100), bdot<=F(-99,100))

for D in range(4,13):
    N,rows,rhs,cut,E = model(D)
    label = "deletion + leaf bound"
    cert = certificate(N,rows[:cut],rhs[:cut])
    if cert is None:
        label += " + induced-path count"
        cert = certificate(N,rows,rhs)
    print("Delta",D,"allowed cycle type pairs",E,
          (label,cert) if cert else "not excluded by verified certificate",
          flush=True)
```
