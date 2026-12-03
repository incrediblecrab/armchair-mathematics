```python
from collections import defaultdict
from functools import lru_cache
from math import isqrt, lcm
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, vstack

# Strengthen the leaf test on the same deletion-reduced kernels.
# Force a star at a Delta-vertex into a spanning tree. A diameter path
# misses at least Delta-2 of its neighbors, at most one of which is a leaf.
# It also misses at least p-2 original leaves. Thus n-2rad >= p+Delta-5.
#
# More generally, pick branch centers I and assign each noncenter cyclic
# neighbor of I to one adjacent center. Extend this disjoint star forest to
# a spanning tree. Its diameter path uses <=3 vertices per star, so misses
# >= |N_cyc(I)\I|-2|I| branch vertices, independently of missed pendants.
M = 10**8
Q = M*M

@lru_cache(None)
def inv(d):
    x = isqrt(Q//d)
    return x, x + (x*x*d != Q)

def h(d):
    return inv(d-1)[1]-inv(d)[0]

def attach(t):
    d,r,l = t
    return l*M+(d-r-l)*inv(2)[1]

def end(t):
    d,r,l = t
    return h(d)*((r-1)*inv(3)[1]+attach(t))

def model(D):
    T = [(d,r,l) for d in range(3,D+1) for r in [0,*range(2,d+1)]
         for l in range(1+min(1,d-r))]
    B = len(T)
    P = B
    O = B+1                   # counts off the paper's long induced path
    E0 = O+B
    edges = [(i,j) for i,t in enumerate(T) if t[1]
             for j in range(i+1) if T[j][1]
             and end(t)+end(T[j]) > M*inv(t[0]*T[j][0])[0]
             and not (t[0]==T[j][0]==3 and t[2]==T[j][2]==0)]
    N = E0+len(edges)
    rows = []
    def add(row,b,unit=1):
        rows.append(({i:v for i,v in row.items() if v},b,unit))
    def neg(A):
        return {i:-v for i,v in A.items()}
    def vert(fn):
        return {i:fn(*t) for i,t in enumerate(T)}

    S = {P:(M-inv(2)[0])**2}
    ports = [defaultdict(int) for _ in T]
    orient = [defaultdict(int) for _ in T]
    delta = {}
    for i,(d,r,l) in enumerate(T):
        w = inv(2)[1]-inv(d)[0]
        S[i] = d*w*w+2*l*(M-inv(2)[0])*w
        ports[i][i] = -r
        delta[i] = orient[i][i] = h(d)*r*attach(T[i])
        add({O+i:1,i:-1},0)
    for z,(i,j) in enumerate(edges,E0):
        d,e = T[i][0],T[j][0]
        S[z] = -2*(inv(2)[0]-inv(d)[1])*(inv(2)[0]-inv(e)[1])
        removed = M*inv(d*e)[0]
        delta[z] = -removed
        for v,u in ((i,j),(j,i)):
            dv,rv,_ = T[v]
            ports[v][z] += 1
            own = h(dv)*(rv-1)*inv(T[u][0])[1]
            delta[z] += own
            orient[v][z] += own+end(T[u])-removed
    for i,t in enumerate(T):
        if t[1]:
            add(ports[i],0)
            add(neg(ports[i]),0)
            add(neg(orient[i]),0,Q)
    add(neg(delta),0,Q)
    add({**vert(lambda d,r,l:l),P:-1},0)
    add({**vert(lambda d,r,l:r-d),P:1},0)
    add(vert(lambda d,r,l:-int(d==D)),-1)
    add({**vert(lambda d,r,l:2-d),P:1},-26)
    add({**vert(lambda d,r,l:-d),P:-1},-72)
    Z = lcm(*range(1,D+2))
    add({**vert(lambda d,r,l:Z*(d-r)-2*Z//(r+1)),P:-Z},-2*Z,2*Z)

    def sleq(A,b):
        row = neg(S)
        for i,v in A.items():
            row[i] = row.get(i,0)+v
        add(row,Q*b,Q)
    sleq({},2-D)
    sleq({P:Q},2)
    sleq({P:Q},5-D)
    # c <= sum_off max(r-1,0) on the induced path, component by component.
    rank = {**vert(lambda d,r,l:d-2),P:-1}
    rank.update({O+i:-2*max(r-1,0) for i,(d,r,l) in enumerate(T)})
    add(rank,-2)
    for pcoef,discount,lcoef in ((0,0,0),(1,2,0),(2,4,1)):
        row = {**vert(lambda d,r,l:-Q*l*lcoef),P:Q*pcoef}
        row.update({O+i:Q for i in range(B)})
        sleq(row,discount+1)
    first = len(rows)

    # Independent center selection. A vertex with r cyclic neighbors having
    # selection probabilities z_j is covered with probability 1-prod(1-z_j)
    # conditional on not being chosen. AM-GM bounds this below by the
    # average of 1-(1-z_j)^r. Integer floors round only toward relaxation.
    cuts = [(3,1,q) for q in (1,2,3,4)]
    cuts += [(d,1,q) for d in sorted(set((4,5,7,D-2,D))) for q in (2,4,8)]
    cuts += [(3,r,4) for r in (3,5,7)]
    for mind,minr,q in cuts:
        z = [q if d>=mind and r>=minr else 0 for d,r,l in T]  # units 1/8
        gain = {i:-2*Q*v//8 for i,v in enumerate(z) if v}
        @lru_cache(None)
        def term(a,b,r):
            return Q*(8-a)*(8**r-(8-b)**r)//(8**(r+1)*r)
        for idx,(i,j) in enumerate(edges,E0):
            v = term(z[i],z[j],T[i][1])+term(z[j],z[i],T[j][1])
            if v:
                gain[idx] = v
        for pcoef,discount,lcoef in ((0,0,0),(1,2,0),(2,4,1)):
            row = gain.copy()
            row[P] = Q*pcoef
            if lcoef:
                for i,t in enumerate(T):
                    row[i] = row.get(i,0)-Q*t[2]
            sleq(row,discount)
    return N,E0,rows,first

def certify(N,E0,rows):
    I,J,V = [],[],[]
    for i,(row,b,unit) in enumerate(rows):
        for j,v in row.items():
            I.append(j); J.append(i); V.append(-v/unit)
    A = coo_matrix((V,(I,J)),shape=(N,len(rows))).tocsr()
    A = vstack([A,np.array([[b/unit for row,b,unit in rows]])],format="csr")
    active = np.r_[np.arange(E0),N]
    for _ in range(45):
        res = linprog(np.ones(len(rows)),A_ub=A[active],b_ub=-np.ones(len(active)),
                      bounds=(0,None),method="highs")
        if res.x is None:
            return None
        values = A @ res.x
        bad = np.flatnonzero(values > -0.75)
        if not len(bad):
            break
        if len(bad)>256:
            bad = bad[np.argsort(values[bad])[-256:]]
        active = np.union1d(active,bad)
    else:
        return None
    scale = lcm(*(unit for _,_,unit in rows))
    y = [max(0,round(float(x)*10**10)) for x in res.x]
    check = [0]*N
    rhs = 0
    for weight,(row,b,unit) in zip(y,rows):
        if weight:
            mul = weight*(scale//unit)
            rhs += mul*b
            for j,v in row.items():
                check[j] += mul*v
    if min(check)<0 or rhs>=0:
        return None
    return sum(bool(v) for v in y),min(check),rhs,scale*10**10

for D in range(11,17):
    N,E0,rows,cut = model(D)
    label = "one forced star"
    cert = certify(N,E0,rows[:cut])
    if cert is None:
        label = "forced star forests"
        cert = certify(N,E0,rows)
    print("Delta",D,"cyclic type pairs",N-E0,
          (label,"exact (support,min yA,yb,denominator)",cert)
          if cert else "not excluded by verified certificate",flush=True)
```
