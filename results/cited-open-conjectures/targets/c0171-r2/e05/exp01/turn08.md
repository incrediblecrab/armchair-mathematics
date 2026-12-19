```python
from collections import defaultdict
from functools import lru_cache
from math import isqrt
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, vstack

# A center-rooted BFS tree supplies a stronger simultaneous eccentricity test.
# Its diameter is >= 2*rad-1 edges (it is a spanning tree) and depth <= rad.
# Thus its diameter path goes through the root and is the union of two
# G-geodesics. It has >= 2*rad vertices. Every vertex sees at most three
# vertices per geodesic, since adjacent vertices differ in BFS depth by <=1.
# An on-path vertex sees <=2 neighbors on its own arm and <=3 on the other.
# In a violation the number of off-path vertices must therefore be < S.

M = 10**8
Q = M*M

@lru_cache(None)
def inv(d):
    x = isqrt(Q//d)
    return x, x + (x*x*d != Q)

def model(D):
    V = [(d,f) for d in range(1,D+1) for f in (0,1)]  # f=1 off BFS path
    B = len(V)
    E = []
    for i,(d,f) in enumerate(V):
        for j,(e,g) in enumerate(V[:i+1]):
            if d==e==1:
                continue
            E.append((i,j,False))
            if e>=3:
                def end(a):
                    return (inv(a-1)[1]-inv(a)[0])*(
                        M+(a-3)*inv(2)[1]+inv(3)[1])
                if end(d)+end(e)>M*inv(d*e)[0]:
                    E.append((i,j,True))
    N = B+len(E)
    rows = []
    def add(row,b=0,unit=1):
        rows.append(({i:v for i,v in row.items() if v},b,unit))
    def neg(A):
        return {i:-v for i,v in A.items()}
    def vert(fn):
        return {i:fn(d,f) for i,(d,f) in enumerate(V)}
    def merge(A,C,scale=1):
        row = dict(A)
        for i,v in C.items():
            row[i] = row.get(i,0)+scale*v
        return row

    deg = [defaultdict(int) for _ in V]
    leaves = [defaultdict(int) for _ in V]
    on = [defaultdict(int) for _ in V]
    onbridge = [defaultdict(int) for _ in V]
    cyc = {}
    S = {}
    doubletwo = {}
    c33 = {}
    direct3leaf = {}
    for z,(i,j,cy) in enumerate(E,B):
        d,f = V[i]
        e,g = V[j]
        S[z] = (inv(e)[1]-inv(d)[0])**2 if d!=e else 0
        if cy:
            cyc[z] = 1
        if d==e==2:
            doubletwo[z] = 1
        if d==e==3 and cy:
            c33[z] = 1
        if (d,e)==(3,1):
            direct3leaf[z] = 1
        for v,u in ((i,j),(j,i)):
            deg[v][z] += 1
            if V[u][0]==1:
                leaves[v][z] += 1
            if not V[u][1]:
                on[v][z] += 1
                if not cy:
                    onbridge[v][z] += 1

    for i,(d,f) in enumerate(V):
        eq = merge(deg[i],{i:-d})
        add(eq)
        add(neg(eq))
        if d>=2:
            add(merge(leaves[i],{i:-1}))
        if f:
            # A bridge to the path precludes any second neighbor on the
            # path: that neighbor and the path would give a bypass.
            cap = min(6,d)
            add(merge(merge(on[i],onbridge[i],cap-1),{i:-cap}))
        else:
            add(merge(on[i],{i:-min(5,d)}))
            # Every bridge with both ends on the path is a path edge.
            add(merge(onbridge[i],{i:-2}))
    add(vert(lambda d,f:int(d==1 and not f)),2)
    add(vert(lambda d,f:-int(d==D)),-1)
    k2 = vert(lambda d,f:d if d!=2 else 0)
    rank2 = vert(lambda d,f:d-2)
    add(neg(k2),-72)
    add(neg(rank2),-26)
    # c>=14 requires >=6 forest edges among simple nonbridges.
    add(merge(rank2,cyc,-2),-14)
    # Each kernel bridge supplies <=2 subdivision vertices.
    add(merge(merge(vert(lambda d,f:int(d==2)),cyc,2),k2,-1))
    add(merge(vert(lambda d,f:-int(d==2)),doubletwo,2))
    add(merge(c33,direct3leaf,-2))

    # The entire BFS diameter path needs two on-neighbor incidences per
    # vertex, except for its two endpoints. Sum positive group deficits
    # by linearizing with nonnegative variables, one per on-path degree.
    slack = {}
    for i,(d,f) in enumerate(V):
        if not f:
            add(merge(neg(on[i]),{i:2,N:-1}))
            slack[N] = 1
            N += 1
    add(slack,2)
    def sleq(A,b):
        add(merge(neg(S),A,Q),Q*b,Q)
    sleq(vert(lambda d,f:f),0)
    sleq({},2-D)
    sleq(vert(lambda d,f:int(d==1)),2)
    sleq(vert(lambda d,f:int(d==1)),5-D)
    # Any path visits at most two pendant chains. Each subdivided
    # pendant chain has its own degree-two neighbor of the leaf.
    dl = {z:1 for z,(i,j,_) in enumerate(E,B) if V[j][0]==1 and V[i][0]>=3}
    offbranch = vert(lambda d,f:int(f and d>=3))
    leaves2 = vert(lambda d,f:2*int(d==1))
    sleq(merge(merge(offbranch,leaves2),dl,-1),4)
    return N,rows,V,E

def run(D):
    N,rows,V,E = model(D)
    I,J,A = [],[],[]
    for i,(row,b,u) in enumerate(rows):
        for j,v in row.items():
            I.append(i); J.append(j); A.append(v/u)
    A = coo_matrix((A,(I,J)),shape=(len(rows),N)).tocsr()
    b = np.array([b/u for _,b,u in rows])
    dual = vstack([-A.T,coo_matrix(b.reshape(1,-1))],format='csr')
    res = linprog(np.ones(len(rows)),A_ub=dual,b_ub=-np.ones(N+1),
                  bounds=(0,None),method="highs")
    if res.x is not None:
        y = [max(0,round(float(z)*10**12)) for z in res.x]
        col = [0]*N
        rhs = 0
        for w,(row,bv,u) in zip(y,rows):
            if w:
                m = w*(Q//u)
                rhs += m*bv
                for j,v in row.items():
                    col[j] += m*v
        if min(col)>=0 and rhs<0:
            print("Delta",D,"verified BFS-path exclusion; variables, multiplier support,"
                  " min yA, yb, denominator:",N,sum(bool(z) for z in y),
                  min(col),rhs,Q*10**12,flush=True)
            return True
    p = linprog(np.r_[np.ones(len(V)),np.zeros(N-len(V))],
                A_ub=A,b_ub=b,bounds=(0,None),method="highs")
    print("Delta",D,"no exact exclusion; numerical relaxation status",p.status,flush=True)
    if p.x is not None:
        print("diagnostic only: (degree, off-path flag, mass) >0.05:",
              [(d,f,round(p.x[i],3)) for i,(d,f) in enumerate(V) if p.x[i]>.05],
              flush=True)
    return False

for D in (8,12,16,20,24,32,48):
    if not run(D) and D>=16:
        break
```
