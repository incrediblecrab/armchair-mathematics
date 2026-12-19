```python
from itertools import product
from functools import cache
from math import comb
from collections import Counter
from time import monotonic
import numpy as np
import networkx as nx

@cache
def C(m,j):
    return comb(m,j) if 0 <= j <= m else 0

@cache
def L(m,j):
    return sum(C(m,k) for k in range(min(m,j)+1))

@cache
def benchmark(p,q,h):
    scores = tuple(2*L(p+2*i,i)*L(q+2*(h-i),h-i) for i in range(h+1))
    B = max(scores)
    return B, tuple(i for i,v in enumerate(scores) if v == B)

def twins(matrix):
    groups, representatives, lookup = [], [], {}
    for i,row in enumerate(np.packbits(matrix,axis=1)):
        key = row.tobytes()
        if key not in lookup:
            lookup[key] = len(groups)
            groups.append([])
            representatives.append(i)
        groups[lookup[key]].append(i)
    return groups,representatives

@cache
def topology(d,p0,q0):
    D,R,K = [],[],[]
    for u in product(range(-d,d+1),range(2),range(2*d),range(2),range(-d,d+1)):
        x,a,j,b,y = u
        P,Q = x>=0 and y+j+b<=d, x+a+j>=d and y<=0
        if P and Q: K.append(u)
        elif Q: D.append(u)
        elif P: R.append(u)
    l = np.asarray(D,dtype=np.int16).T[:,:,None]
    r = np.asarray(R,dtype=np.int16).T[:,None,:]
    x,a,j,b,y = l+r
    # In a cross-pair, x>=-d and y<=d. Thus replacing p,q by
    # min(p,d),min(q,d) does not change either strict threshold test.
    X,Y = p0+x,y-q0
    I = sum(np.maximum(0,v) for v in (X,Y,a-1,j-(2*d-1),b-1))
    O = sum(np.maximum(0,v) for v in (-X,-Y,1-a,2*d-1-j,1-b))
    bad = (I<p0)|(O<q0)
    dg,di = twins(bad)
    rg,ri = twins(bad.T)
    reduced = bad[np.ix_(di,ri)]
    adj = [tuple(map(int,np.flatnonzero(row))) for row in reduced]
    return D,R,K,dg,rg,adj

def run(p,q,r,s,d):
    m,k = p+2*r,q+2*s
    n,h = m+k+2*d+1,r+s+d
    B,splits = benchmark(p,q,h)
    D,R,K,dg,rg,adj = topology(d,min(d,p),min(d,q))
    X = {i:(L(m,r-d) if i==d else C(m,r-i)) for i in range(-d,d+1)}
    Y = {i:(L(k,s-d) if i==-d else C(k,s+i)) for i in range(-d,d+1)}
    def wt(u):
        x,a,j,b,y = u
        return X[x]*C(2*d-1,j)*Y[y]
    common = sum(map(wt,K))
    dw,rw = list(map(wt,D)),list(map(wt,R))
    P,Q = common+sum(rw),common+sum(dw)
    assert (P,Q)==(2*L(m,r)*L(k+2*d,s+d),2*L(m+2*d,r+d)*L(k,s))
    W = [sum(dw[i] for i in g) for g in dg]
    V = [sum(rw[i] for i in g) for g in rg]
    G = nx.DiGraph()
    source,sink = -1,-2
    G.add_nodes_from((source,sink))
    offset,inf = len(W), (1<<n)+1
    for i,v in enumerate(V):
        if v: G.add_edge(offset+i,sink,capacity=v)
    for i,w in enumerate(W):
        if not w: continue
        G.add_edge(source,i,capacity=w)
        G.add_edges_from(((i,offset+j) for j in adj[i] if V[j]),capacity=inf)
    cut,(left,right) = nx.minimum_cut(G,source,sink)
    assert cut == sum(e["capacity"] for i,j,e in G.edges(data=True) if i in left and j in right)
    donors = [D[u] for i,g in enumerate(dg) if i in left for u in g if dw[u]]
    removed = [R[u] for j,g in enumerate(rg) if offset+j in left for u in g if rw[u]]
    opt = P+sum(map(wt,donors))-sum(map(wt,removed))
    assert opt==P+Q-common-cut and opt>=max(P,Q)
    stats = (opt>max(P,Q),(opt>B)-(opt<B))
    info = dict(params=(p,q,r,s,d),n=n,P=P,Q=Q,common=common,cut=cut,
                opt=opt,B=B,splits=splits,twins=(len(W),len(V)))
    if opt>B:
        # x=d means >=p+r+d; y=-d means <=s-d. All other offsets are exact.
        info.update(donors=donors,removed=removed)
    return stats,info

# Test symmetric transfers first, then asymmetric transfers straddling and
# adjoining an optimal Katona split, as well as both extreme placements.
jobs = []
for t in (2,3,4,6,10,20,50,100):
    for d in (2,3,4,5):
        jobs.append((t,t,t,t,d))
for h in (6,12,24,55,100):
    for p,q in ((2,2),(2,3),(2,8),(2,32),(2,162),(3,12),(5,8),
                (8,32),(16,100),(32,64),(64,162)):
        B,splits = benchmark(p,q,h)
        for d in (2,3,4,5):
            for r in sorted({0,h-d,h//2-d//2} |
                            {i-v for i in splits for v in (0,d//2,d)}):
                if 0<=r<=h-d: jobs.append((p,q,r,h-r-d,d))

start = monotonic()
counts,best = Counter(),None
for i,job in enumerate(dict.fromkeys(jobs),1):
    stat,z = run(*job)
    counts[(job[-1],*stat)] += 1
    if i<=4: print("symmetric example",z,flush=True)
    if stat[0] and (best is None or z["opt"]*best["B"]>best["opt"]*z["B"]):
        best = z
    if stat[1]>0:
        print("COUNTEREXAMPLE",z,flush=True)
        break
    if monotonic()-start>235:
        print("stopped at job",i,job,flush=True)
        break
print("results (d, beats both inputs, sign versus B):",sorted(counts.items()))
print("best strict improvement over both inputs:",best)
```
