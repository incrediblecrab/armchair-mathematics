```python
import os
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[k] = "1"
from itertools import combinations, product, islice
from collections import Counter
from fractions import Fraction as F
from math import lcm
from time import monotonic
import networkx as nx
import numpy as np
from scipy.optimize import linprog

start = monotonic()
skip = 5279
G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
L = [x+2*(i in {2,5,6,12,14,15,17,24,29}) for i,x in enumerate(
    (2,4,1,1,5,5,5,1,1,5,1,1,5,5,1,2,4,5,1,5,1,1,1,5,1,5,1,1,1,1))]
V = tuple(v for v in range(12) if v not in (0,3))
pairs = {v:[p for p in combinations(sorted(G[v]),2) if G.has_edge(*p)] for v in V}
for (u,v),l in zip(E,L):
    G[u][v]["l"] = l
for v in G:
    G.nodes[v]["eligible"] = v in V
autos = nx.algorithms.isomorphism.GraphMatcher(
    G,G,node_match=lambda a,b:a["eligible"]==b["eligible"],
    edge_match=lambda a,b:a["l"]==b["l"])
actions = [{(v,c):(f[v],pairs[f[v]].index(tuple(sorted(f[w] for w in p))))
            for v in V for c,p in enumerate(pairs[v])} for f in autos.isomorphisms_iter()]
print("Length-preserving automorphisms:",len(actions),flush=True)

short = []
def dfs(v,p,d):
    for w in G[p[-1]]:
        h = d+G[p[-1]][w]["l"]
        if h<=7:
            if w==v and len(p)>=3 and p[1]<p[-1]:
                short.append((p,h))
            elif w>v and w not in p:
                dfs(v,p+(w,),h)
for v in G:
    dfs(v,(v,),0)
base = np.array([h for p,h in short])
assert sorted(base)==[4,4,4,6]
cross = {(v,c):[int((p[p.index(v)-1] in pair)^(p[(p.index(v)+1)%len(p)] in pair))
                if v in p else 0 for p,h in short] for v in V for c,pair in enumerate(pairs[v])}
ls = list(product((1,3,5),repeat=3))
lengths = np.array(ls)
pred = [[ls.index(t[:j]+(t[j]-2,)+t[j+1:]) for j in range(3) if t[j]>1] for t in ls]
def minima():
    for vs in combinations(V,3):
        for cs in product(range(5),repeat=3):
            h = base+lengths@np.array([cross[v,c] for v,c in zip(vs,cs)])
            ok = ~np.any(((h&1)==1)&(h<9),axis=1)
            for i in np.flatnonzero(ok):
                if not any(ok[a] for a in pred[i]):
                    yield vs,cs,ls[i]

def paths(vs,cs,t):
    move = {(v,w):12+j for j,(v,c) in enumerate(zip(vs,cs)) for w in pairs[v][c]}
    return [(move.get((u,v),u),move.get((v,u),v),l) for (u,v),l in zip(E,L)]+[
        (v,12+j,d) for j,(v,d) in enumerate(zip(vs,t))]

B = ((np.arange(32768)[None,:] >> np.arange(15)[:,None])&1).astype(np.int8)
both = np.packbits(B[:,None,:]&B[None,:,:],axis=2,bitorder="little")
def ints(vals):
    fs = [F(float(t)).limit_denominator(1000000) for t in vals]
    den = lcm(*(f.denominator for f in fs))
    nums = [f.numerator*(den//f.denominator) for f in fs]
    return den,np.array(nums,dtype=np.int64 if max(den,sum(map(abs,nums)))<2**54 else object)

def price(P):
    bad = np.zeros(4096,dtype=np.uint8)
    es = []
    for i,(u,v,l) in enumerate(P):
        if l==1:
            bad |= both[u,v]
        else:
            es.append((i,u,v,l))
    ids = np.flatnonzero(np.unpackbits(~bad,bitorder="little"))
    b = B[:,ids]
    S = 1-2*b
    D = np.array([b[u]^b[v]^(l&1) for i,u,v,l in es])
    lengths = np.array([l for i,u,v,l in es])
    r = linprog(-np.ones(len(ids)),A_eq=S,b_eq=np.ones(15),A_ub=D,b_ub=lengths,method="highs-ds")
    assert r.success,r.message
    js = np.flatnonzero(r.x>0)
    p,m = ints(r.x[js])
    assert np.all(m>=0) and np.all(S[:,js]@m==p)
    assert all(int(a)<=int(b)*p for a,b in zip(D[:,js]@m,lengths))
    d,y = ints(np.r_[-r.eqlin.marginals,-r.ineqlin.marginals])
    z,w = y[:15],y[15:]
    assert np.all(w>=0) and np.all(z@S+w@D>=d)
    T = F(sum(map(int,m)),p)
    assert T==F(sum(map(int,z))+sum(int(a)*int(b) for a,b in zip(w,lengths)),d)
    cert = (p,[(int(ids[j]),int(a)) for j,a in zip(js,m) if a],
            d,list(map(int,z)),[(e[0],int(a)) for e,a in zip(es,w) if a])
    return 2*T/(T-1),cert

rows = list(minima())
assert len(rows)==15228
cache,hist = {},Counter()
best = F(0)
end = skip
for vs,cs,t in islice(rows,skip,None):
    if monotonic()-start>279:
        break
    key = min(tuple(sorted((*f[v,c],l) for v,c,l in zip(vs,cs,t))) for f in actions)
    if key not in cache:
        c,cert = price(paths(vs,cs,t))
        cache[key] = c
        if c>best:
            best = c
            arg = (vs,[pairs[v][j] for v,j in zip(vs,cs)],t)
            if c>F(30,13):
                print("New high:",c,arg,"matching exact certificates:",cert,flush=True)
            if c>F(7,3):
                raise SystemExit
    hist[cache[key]] += 1
    end += 1
    if (end-skip)%2500==0:
        print("End index",end,"distinct LPs",len(cache),"maximum",best,"elapsed",round(monotonic()-start,1),flush=True)
print("Covered triple minima zero-based half-open range:",skip,end,"of",len(rows))
print("Range histogram:",[(str(c),hist[c]) for c in sorted(hist)])
print("Range maximum:",str(best),arg,"elapsed",round(monotonic()-start,1))
```
