```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product, islice
from math import lcm
import networkx as nx
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint

G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
L = [x+2*(i in {2,5,6,12,14,15,17,24,29}) for i,x in enumerate(
    (2,4,1,1,5,5,5,1,1,5,1,1,5,5,1,2,4,5,1,5,1,1,1,5,1,5,1,1,1,1))]
H = {5,7,8,10,11,17,18,20,21,22,24,25,26,27,28,29}
V = tuple(v for v in range(12) if v not in (0,3))
pairs = {v:[p for p in combinations(sorted(G[v]),2) if G.has_edge(*p)] for v in V}
length = {frozenset(e):l for e,l in zip(E,L)}

def paths(vs,cs,ls):
    move = {(v,w):12+j for j,(v,c) in enumerate(zip(vs,cs)) for w in pairs[v][c]}
    return [(move.get((u,v),u),move.get((v,u),v),l) for (u,v),l in zip(E,L)]+[
        (v,12+j,d) for j,(v,d) in enumerate(zip(vs,ls))]

short = []
def dfs(v,p,d):
    for w in G[p[-1]]:
        h = d+length[frozenset((p[-1],w))]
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

B = ((np.arange(32768)[None,:] >> np.arange(15)[:,None])&1).astype(np.int8)
both = np.packbits(B[:,None,:]&B[None,:,:],axis=2,bitorder="little")
def integers(vals):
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
    ll = np.array([l for i,u,v,l in es])
    r = linprog(-np.ones(len(ids)),A_eq=S,b_eq=np.ones(15),A_ub=D,b_ub=ll,method="highs-ds")
    assert r.success,r.message
    js = np.flatnonzero(r.x>0)
    p,m = integers(r.x[js])
    assert np.all(m>=0) and np.all(S[:,js]@m==p)
    assert all(int(a)<=int(b)*p for a,b in zip(D[:,js]@m,ll))
    d,y = integers(np.r_[-r.eqlin.marginals,-r.ineqlin.marginals])
    z,w = y[:15],y[15:]
    assert np.all(w>=0) and np.all(z@S+w@D>=d)
    T = F(sum(map(int,m)),p)
    assert T==F(sum(map(int,z))+sum(int(a)*int(b) for a,b in zip(w,ll)),d)
    return 2*T/(T-1),(p,list(zip(ids[js].tolist(),m.tolist())),d,z.tolist(),
                        [(e[0],int(a)) for e,a in zip(es,w) if a])

hist = Counter()
for vs,cs,t in islice(minima(),14831,None):
    c,cert = price(paths(vs,cs,t))
    hist[c] += 1
    if c>F(30,13):
        print("NEW MAXIMUM",str(c),vs,[pairs[v][i] for v,i in zip(vs,cs)],t,cert,flush=True)
assert sum(hist.values())==397
print("Last 397:",[(str(c),hist[c]) for c in sorted(hist)],flush=True)
hist.update({F(9,4):4013,F(43,19):4,F(34,15):42,F(25,11):3056,F(41,18):12,
             F(16,7):6435,F(23,10):1213,F(30,13):56})
assert sum(hist.values())==15228
print("All triple minima:",[(str(c),hist[c]) for c in sorted(hist)],flush=True)

# Give one maximizer of the original length-(5,5) search directly in
# the paper's definitions, without requiring anyone to reproduce an LP.
vs = (1,2)
cs = (pairs[1].index((0,5)),pairs[2].index((3,9)))
P = paths(vs,cs,(5,5))
b = B[:14,:16384]
score = b[list(V)].sum(axis=0,dtype=np.int16)
W = len(V)
for i,(u,v,l) in enumerate(P):
    if l==1:
        score -= 100*(b[u]&b[v])
    elif i in H:
        W += l-1
        score += l//2-((b[u]&b[v]) if l%2 else (b[u]|b[v]))
print("Example reweighting: positive original terminals except 0,3; interiors on H only.",
      "W,A,attaining terminal mask:",W,int(score.max()),int(score.argmax()),flush=True)
assert (W,int(score.max()))==(30,13)

law = [(440,1),(575,3),(1174,1),(1186,1),(1214,2),(1344,1),(1456,2),
       (1472,2),(2368,3),(2573,1),(2575,2),(2625,3),(695,4),(3400,4)]
colors = [m for m,k in law for _ in range(k)]
C = [sum(1<<j for j,m in enumerate(colors) if (m>>v)&1) for v in range(12)]
assert len(colors)==30 and all(c.bit_count()==13 for c in C)
U = (1<<30)-1
for clone in (12,13):
    adj = [(v if u==clone else u,l) for u,v,l in P if clone in (u,v)]
    assert all(v<12 for v,l in adj)
    rows = [[1]*30]
    lo,hi = [13],[13]
    for v,l in adj:
        rows.append([(C[v]>>i)&1 for i in range(30)])
        lo.append(0 if l%2 else max(0,13-(l//2)*4))
        hi.append(min(13,(l//2)*4) if l%2 else 13)
    r = milp(np.arange(30,dtype=float),integrality=np.ones(30),bounds=Bounds(0,1),
             constraints=LinearConstraint(rows,lo,hi))
    assert r.success,r.message
    C.append(sum(1<<i for i,t in enumerate(r.x) if t>0.5))

def first(mask,n):
    out = 0
    for _ in range(n):
        assert mask
        b = mask&-mask
        mask ^= b
        out |= b
    return out

def extend(x,y,l):
    q = l//2
    goal = y
    if l%2:
        goal = (x & ~y) | first(U & ~(x|y),(x&y).bit_count())
    walk = [x]
    for _ in range(q):
        step = min(4,(x & ~goal).bit_count())
        nxt = (x ^ first(x & ~goal,step)) | first(goal & ~x,step)
        walk.extend((first(U & ~(x|nxt),13),nxt))
        x = nxt
    assert x==goal
    if l%2:
        walk.append(y)
    assert len(walk)==l+1 and all(v.bit_count()==13 for v in walk)
    assert all((a&b)==0 for a,b in zip(walk,walk[1:]))
    return walk

expanded = nx.Graph()
expanded.add_nodes_from(range(14))
allcolors = C.copy()
for u,v,l in P:
    walk = extend(C[u],C[v],l)
    m = len(allcolors)
    allcolors.extend(walk[1:-1])
    nx.add_path(expanded,[u,*range(m,m+l-1),v])
assert all((allcolors[u]&allcolors[v])==0 for u,v in expanded.edges())
assert nx.check_planarity(expanded)[0]
cover = nx.Graph()
for u,v in expanded.edges():
    cover.add_edges_from([((u,0),(v,1)),((u,1),(v,0))])
g = min(nx.shortest_path_length(cover,(v,0),(v,1)) for v in expanded)
assert g==9
print("Example (vertices,edges,odd girth):",len(expanded),expanded.number_of_edges(),g)
print("Verified (30:13) terminal color masks, vertices 0 through 13:",[hex(c) for c in C])
```
