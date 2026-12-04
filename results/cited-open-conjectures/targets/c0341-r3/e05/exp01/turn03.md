```python
import os
for var in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[var] = "1"
from itertools import combinations, product
from collections import Counter
from fractions import Fraction as F
from math import lcm
from time import monotonic
import networkx as nx
import numpy as np
from scipy.optimize import linprog

G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
L = [x+2*(i in {2,5,6,12,14,15,17,24,29}) for i,x in enumerate(
    (2,4,1,1,5,5,5,1,1,5,1,1,5,5,1,2,4,5,1,5,1,1,1,5,1,5,1,1,1,1))]
H = {5,7,8,10,11,17,18,20,21,22,24,25,26,27,28,29}
V = [v for v in range(12) if v not in (0,3)]
pairs = {v:[p for p in combinations(sorted(G[v]),2) if G.has_edge(*p)] for v in V}

def paths(vs,cs,ls):
    move = {(v,w):12+j for j,(v,c) in enumerate(zip(vs,cs)) for w in pairs[v][c]}
    return [(move.get((u,v),u),move.get((v,u),v),l) for (u,v),l in zip(E,L)] + [
        (v,12+j,l) for j,(v,l) in enumerate(zip(vs,ls))]

B = ((np.arange(16384)[None,:] >> np.arange(14)[:,None]) & 1).astype(np.int8)
both = B[:,None,:] & B[None,:,:]
either = B[:,None,:] | B[None,:,:]
term = B[V+[12,13]].sum(axis=0,dtype=np.int16)
def alpha(P):
    s = term.copy()
    for i,(u,v,l) in enumerate(P):
        if l == 1:
            s -= 100*both[u,v]
        elif i in H or i >= 30:
            s += l//2 - (both if l%2 else either)[u,v]
    return int(s.max())

def integers(vals):
    fs = [F(float(t)).limit_denominator(1000000) for t in vals]
    den = lcm(*(f.denominator for f in fs))
    nums = [f.numerator*(den//f.denominator) for f in fs]
    dtype = np.int64 if max(den,sum(map(abs,nums))) < 2**55 else object
    return den,np.array(nums,dtype=dtype)

def price(P,n):
    ok = np.ones(1<<n,dtype=bool)
    for u,v,l in P:
        if l==1:
            ok &= ~both[u,v,:1<<n].astype(bool)
    ids = np.flatnonzero(ok)
    b = B[:n,ids]
    S = 1-2*b
    edges = [(i,u,v,l) for i,(u,v,l) in enumerate(P) if l!=1]
    D = np.array([b[u]^b[v]^(l&1) for i,u,v,l in edges])
    lengths = np.array([l for i,u,v,l in edges])
    r = linprog(-np.ones(len(ids)), A_ub=D,b_ub=lengths,A_eq=S,b_eq=np.ones(n),
                method="highs-ds")
    assert r.success,r.message
    js = np.flatnonzero(r.x>0)
    p,m = integers(r.x[js])
    assert np.all(m>=0) and np.all(S[:,js]@m==p)
    assert all(int(a)<=int(b)*p for a,b in zip(D[:,js]@m,lengths))
    d,y = integers(np.r_[-r.eqlin.marginals,-r.ineqlin.marginals])
    z,w = y[:n],y[n:]
    assert np.all(w>=0) and np.all(z@S+w@D>=d)
    T = F(sum(map(int,m)),p)
    assert T==F(sum(map(int,z))+sum(int(a)*int(b) for a,b in zip(w,lengths)),d)
    cert = (p,[(int(ids[j]),int(a)) for j,a in zip(js,m) if a],
            d,list(map(int,z)),[(e[0],int(a)) for e,a in zip(edges,w) if a])
    return 2*T/(T-1),cert

start = monotonic()
assert price(paths((),(),()),12)[0] == F(30,13)
rows = []
for vs in combinations(V,2):
    for cs in product(range(5),repeat=2):
        P = paths(vs,cs,(5,5))
        rows.append((alpha(P),vs,cs))
rows.sort()
assert Counter(a for a,_,_ in rows)=={18:40,19:1085}
hist = Counter()
best = {}
for i,(a,vs,cs) in enumerate(rows):
    if i>=40 and monotonic()-start>265:
        break
    chi,cert = price(paths(vs,cs,(5,5)),14)
    hist[a,chi] += 1
    if a not in best or chi>best[a][0]:
        best[a] = (chi,vs,cs,cert)
    if i==39:
        print("All 40 near misses:",sorted((str(c),n) for (_,c),n in hist.items()),flush=True)
    if chi>F(7,3):
        print("STRICT",vs,cs,chi,cert,flush=True)
        break
print("Exactly priced:",sum(hist.values()),"of 1125")
for a,(c,vs,cs,cert) in best.items():
    print("A",a,"histogram",[(str(v),hist[a,v]) for v in sorted(v for h,v in hist if h==a)])
    print("Maximum",str(c),"gap",str(F(7,3)-c),"vertices",vs,"moved pairs",
          [pairs[v][j] for v,j in zip(vs,cs)],"cert",cert)
```

