```python
import itertools as it
from collections import Counter
from functools import lru_cache
import networkx as nx

M = [x for x in range(256) if x.bit_count() == 3]
mid = {x:i for i,x in enumerate(M)}
dis = [[j for j,y in enumerate(M) if not x&y] for x in M]
def coord(x,y,z):
    return ((x&y).bit_count(), (x&z).bit_count(), (y&z).bit_count(), (x&y&z).bit_count())
P = sorted({coord(7,y,z) for y,z in it.product(M,repeat=2)})
idx = {p:i for i,p in enumerate(P)}
groups = {
    (0,0,0): [3,72,8389120,176,16780288,33820672,16985522176,111470608384,
              115769638912,6848503856,6848506880,11416461456,11416727552,
              106251248640,106268028928,223207440384,223211503616,257567047680],
    (0,0,1): [4,141734051840], (0,1,0): [256,146033082368],
    (1,0,0): [17179869184,240518168576], (1,1,1): [137438953472]
}
pat = {b:p for p,bs in groups.items() for b in bs}
B = sorted(pat)
def swap(b):
    return sum(1<<idx[y,x,z,t] for i,(x,y,z,t) in enumerate(P) if b>>i&1)
def mirror(v):
    a,b,c=v
    return (swap(a),swap(c),swap(b))
def legal(v):
    a,b,c=map(pat.get,v)
    return not (a[2] and b[2] and c[2]) and not (b[1] and c[0])
def bits(r):
    while r:
        low=r&-r
        yield low.bit_length()-1
        r-=low

@lru_cache(None)
def tables(u):
    # For every compatible transition, retain actual port masks, not just a Boolean.
    d = dis[mid[u]]
    local = [[[(1<<idx[coord(M[z],x,y)],M[z]) for z in d] for y in M] for x in M]
    out={}
    for b in B:
        valid=[[next((z for k,z in cell if k&b),0) for cell in row] for row in local]
        masks=[]
        witness={}
        for s in range(56):
            row=0
            for x in dis[s]:
                for j,z in enumerate(valid[x]):
                    if z and not row>>j&1:
                        witness[s,j]=(z,M[x],M[j])
                        row|=1<<j
            masks.append(row)
        out[b]=(tuple(masks),witness)
    return out

@lru_cache(None)
def transpose(T):
    return tuple(sum(1<<i for i,r in enumerate(T) if r>>j&1) for j in range(56))
def certificate(v,d):
    (A,X),(B,Y),(C,Z)=[tables(u)[b] for u,b in zip(d,v)]
    Ct=transpose(C)
    for s,r in enumerate(A):
        for t in bits(r):
            hmask=B[t]&Ct[s]
            if hmask:
                h=(hmask&-hmask).bit_length()-1
                return (d,X[s,t],Y[t,h],Z[h,s])
    raise AssertionError(("no coloring",v,d))

# Check the primal joint-trace LP directly. Its column is a six-trit word
# (neither endpoint, first endpoint, second endpoint); lambda is scaled by 8.
# The seven nonconstant moments determine each eight-entry marginal trace law.
edges=[(0,0,1,0),(0,1,2,0),(0,2,3,0),(1,2,2,1),(2,2,3,1),(3,2,1,1)]
def verify_lp(triples,v):
    lam=Counter()
    for c in range(8):
        word=[]
        for i,k,j,l in edges:
            x=(triples[i][k]>>c)&1
            y=(triples[j][l]>>c)&1
            assert not x*y
            word.append(x+2*y)
        lam[tuple(word)]+=1
    assert sum(lam.values())==8 and all(x>0 for x in lam.values())
    marg=[[0]*8 for _ in range(4)]
    for word,w in lam.items():
        local=[0]*4
        for trit,(i,k,j,l) in zip(word,edges):
            if trit==1: local[i]|=1<<k
            if trit==2: local[j]|=1<<l
        for i,s in enumerate(local): marg[i][s]+=w
    for mass,b in zip(marg,(131076,)+v):
        def mom(mask):
            return sum(w for j,w in enumerate(mass) if j&mask==mask)
        assert [mom(k) for k in (0,1,2,4)]==[8,3,3,3]
        p=tuple(mom(k) for k in (3,5,6,7))
        assert b>>idx[p]&1
    return len(lam)

hist=Counter()
num=0
for v in it.product(B,repeat=3):
    if not legal(v) or v>mirror(v): continue
    for d in ((7,56,56),(7,25,25)):
        hist[verify_lp(certificate(v,d),v)]+=1
        num+=1
assert num==2*7762
print("exact primal LP witnesses checked:",num,"number of occupied joint traces:",dict(sorted(hist.items())))

# Sharpness within this very family: D', singleton, extended tight octagon, singleton.
E=[(0,4),(1,4),(0,5),(1,5),(0,2),(2,3),(3,1),(5,6)]
E += [(8+i,8+(i+1)%8) for i in range(8)]+[(8,12),(11,15),(9,16)]
E += [(4,7),(6,16),(6,17),(7,16),(7,17),(10,17)]
G=nx.Graph(E)
assert set(G)==set(range(18)) and len(G.edges)==len(E)
print("sharp example edges:",sorted(tuple(sorted(e)) for e in E))
print("n, m, planar, max degree, triangles:",len(G),len(E),nx.check_planarity(G)[0],
      max(dict(G.degree()).values()),sum(nx.triangles(G).values())//3)
a=[sum(1<<j for j in G[i]) for i in range(18)]
ind=[0]
for i in range(18):
    ind.extend([s|(1<<i) for s in ind if not a[i]&s])
core=sum(1<<i for i in range(8,16))
print("alpha, w(V), alpha_w for w=1 on 8..15:",max(s.bit_count() for s in ind),core.bit_count(),
      max((s&core).bit_count() for s in ind))
def color(ds):
    while True:
        old=ds
        ds=[{x for x in ds[i] if all(any(not x&y for y in ds[j]) for j in G[i])} for i in range(18)]
        if any(not s for s in ds): return None
        if ds==old: break
    i=min((i for i in range(18) if len(ds[i])>1),key=lambda i:len(ds[i]),default=None)
    if i is None: return tuple(next(iter(s)) for s in ds)
    for x in sorted(ds[i]):
        got=color(ds[:i]+[{x}]+ds[i+1:])
        if got: return got
for fixed in ((7,56),(7,25)):
    ds=[set(M) for _ in G]
    ds[4],ds[6]=map(lambda x:{x},fixed)
    col=color(ds)
    assert col and all(x.bit_count()==3 for x in col) and all(not col[i]&col[j] for i,j in E)
    print("sharp example vertex masks, order 0..17:",col)
```
