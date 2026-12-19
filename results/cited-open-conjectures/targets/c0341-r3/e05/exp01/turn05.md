```python
import os
for name in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"
from collections import Counter
from itertools import combinations, product
from fractions import Fraction as F
from math import lcm
from time import monotonic
import networkx as nx
import numpy as np
from scipy.optimize import linprog

start = monotonic()
G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
L = [x+2*(i in {2,5,6,12,14,15,17,24,29}) for i,x in enumerate(
    (2,4,1,1,5,5,5,1,1,5,1,1,5,5,1,2,4,5,1,5,1,1,1,5,1,5,1,1,1,1))]
V = tuple(v for v in range(12) if v not in (0,3))
pairs = {v:[p for p in combinations(sorted(G[v]),2) if G.has_edge(*p)] for v in V}
length = {frozenset(e):l for e,l in zip(E,L)}
short = []
def dfs(s,p,d):
    for w in G[p[-1]]:
        h = d+length[frozenset((p[-1],w))]
        if h<=7:
            if w==s and len(p)>=3 and p[1]<p[-1]:
                short.append((p,h))
            elif w>s and w not in p:
                dfs(s,p+(w,),h)
for v in G:
    dfs(v,(v,),0)
base = np.array([h for p,h in short])
assert sorted(base)==[4,4,4,6]
cross = {}
for v in V:
    for c,pair in enumerate(pairs[v]):
        cross[v,c] = np.array([
            int((p[p.index(v)-1] in pair) ^ (p[(p.index(v)+1)%len(p)] in pair))
            if v in p else 0 for p,h in short])

def minima(s):
    ls = list(product((1,3,5),repeat=s))
    lengths = np.array(ls)
    # Eligibility is upward closed for each topology: adding two edges
    # to a private path preserves parity and cannot shorten any cycle.
    pred = [[ls.index(t[:j]+(t[j]-2,)+t[j+1:]) for j in range(s) if t[j]>1]
            for t in ls]
    for vs in combinations(V,s):
        for cs in product(range(5),repeat=s):
            h = base+lengths@np.array([cross[v,c] for v,c in zip(vs,cs)])
            ok = ~np.any(((h&1)==1)&(h<9),axis=1)
            move = {(v,w):12+j for j,(v,c) in enumerate(zip(vs,cs)) for w in pairs[v][c]}
            old = [(move.get((u,v),u),move.get((v,u),v),l) for (u,v),l in zip(E,L)]
            for i in np.flatnonzero(ok):
                if not any(ok[a] for a in pred[i]):
                    yield vs,cs,ls[i],old+[(v,12+j,d) for j,(v,d) in enumerate(zip(vs,ls[i]))]

B = ((np.arange(1<<15)[None,:] >> np.arange(15)[:,None])&1).astype(np.int8)
both = np.packbits(B[:,None,:]&B[None,:,:],axis=2,bitorder="little")
def ints(vals):
    fs = [F(float(t)).limit_denominator(1000000) for t in vals]
    den = lcm(*(f.denominator for f in fs))
    nums = [f.numerator*(den//f.denominator) for f in fs]
    return den,np.array(nums,dtype=np.int64 if max(den,sum(map(abs,nums)))<2**54 else object)

def price(P,n):
    bad = np.zeros(1<<(n-3),dtype=np.uint8)
    edges = []
    for i,(u,v,l) in enumerate(P):
        if l==1:
            bad |= both[u,v,:len(bad)]
        else:
            edges.append((i,u,v,l))
    ids = np.flatnonzero(np.unpackbits(~bad,bitorder="little"))
    b = B[:n,ids]
    S = 1-2*b
    D = np.array([b[u]^b[v]^(l&1) for i,u,v,l in edges])
    lengths = np.array([l for i,u,v,l in edges])
    r = linprog(-np.ones(len(ids)),A_eq=S,b_eq=np.ones(n),A_ub=D,b_ub=lengths,method="highs-ds")
    assert r.success,r.message
    js = np.flatnonzero(r.x>0)
    p,m = ints(r.x[js])
    assert np.all(m>=0) and np.all(S[:,js]@m==p)
    assert all(int(a)<=int(b)*p for a,b in zip(D[:,js]@m,lengths))
    d,y = ints(np.r_[-r.eqlin.marginals,-r.ineqlin.marginals])
    z,w = y[:n],y[n:]
    assert np.all(w>=0) and np.all(z@S+w@D>=d)
    T = F(sum(map(int,m)),p)
    assert T==F(sum(map(int,z))+sum(int(a)*int(b) for a,b in zip(w,lengths)),d)
    cert = (p,[(int(ids[j]),int(a)) for j,a in zip(js,m) if a],
            d,list(map(int,z)),[(e[0],int(a)) for e,a in zip(edges,w) if a])
    return 2*T/(T-1),cert

assert price([(u,v,l) for (u,v),l in zip(E,L)],12)[0]==F(30,13)
for s in (1,2,3):
    hist = Counter()
    best = None
    for vs,cs,ls,P in minima(s):
        if monotonic()-start>252:
            break
        c,cert = price(P,12+s)
        hist[c] += 1
        if best is None or c>best[0]:
            best = (c,vs,cs,ls,cert)
        if c>F(7,3):
            print("STRICT",s,vs,[pairs[v][i] for v,i in zip(vs,cs)],ls,c,cert,flush=True)
            raise SystemExit
        if s==3 and sum(hist.values())%2500==0:
            print("Triples priced",sum(hist.values()),"maximum",best[0],"elapsed",round(monotonic()-start,1),flush=True)
    total = sum(hist.values())
    print("Splits",s,"exactly priced minima",total,"of",(50,1125,15228)[s-1],
          "histogram",[(str(v),hist[v]) for v in sorted(hist)],flush=True)
    if best:
        c,vs,cs,ls,cert = best
        print("Maximum",str(c),"gap",str(F(7,3)-c),"vertices",vs,"moved pairs",
              [pairs[v][i] for v,i in zip(vs,cs)],"lengths",ls,"certificate",cert,
              "elapsed",round(monotonic()-start,1),flush=True)
    if total<(50,1125,15228)[s-1]:
        break
```
