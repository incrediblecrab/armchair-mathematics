```python
import itertools
from collections import Counter
from functools import lru_cache
import networkx as nx
import numpy as np

g = nx.from_graph6_bytes(b"Q|eKKE@_M?gBTD[?b_OKC?kcB_G")
planar, emb = nx.check_planarity(g)
assert planar
rim = tuple(emb.neighbors_cw_order(7))
U = {6,8,17}
fs = {tuple(sorted(emb.traverse_face(u,v))) for u,v in emb.edges()}
marks = sorted(f for f in fs if 7 not in f and not U.intersection(f))
g.remove_node(7)
assert len(marks)==21 and set(g)-set(itertools.chain(*marks))==U
assert min(dict(g.degree()).values())>=3
print("H rim and marked faces:", rim, marks, flush=True)

# Generate precisely the core maps rainbow on all marked faces. Fix one face
# to 012; each resulting orbit has exactly 24 labeled core maps.
req = {v:set() for v in g}
for f in marks:
    for u,v in itertools.combinations(f,2):
        req[u].add(v); req[v].add(u)
done = set(marks[0])
C = np.zeros((1,18),np.uint8)
C[0,list(marks[0])] = (0,1,2)
while done!=set(g):
    v = max(set(g)-done,key=lambda u:(len(req[u]&done),len(req[u]),-u))
    used = np.zeros(len(C),np.uint8)
    for u in req[v]&done:
        used |= np.uint8(1)<<C[:,u]
    blocks = []
    for c in range(4):
        block = C[(used & (1<<c))==0].copy()
        block[:,v] = c
        blocks.append(block)
    C = np.concatenate(blocks)
    done.add(v)

pc = np.array([a.bit_count() for a in range(16)])
seen = np.zeros_like(C)
for v in g:
    for u in g[v]: seen[:,v] |= np.uint8(1)<<C[:,u]
cap = np.where(pc>=3,15,np.arange(16)).astype(np.uint8)
stand = np.all(pc[seen[:,sorted(U)]]>=3,axis=1)
assert int(stand.sum())*24==67968
pairverts = np.zeros(len(C),np.int32)
for v in set(g)-U:
    assert min(pc[seen[:,v]])>=2
    pairverts += (pc[seen[:,v]]==2).astype(np.int32)<<v

# At a touched vertex seeing only two core colors, failure means every
# incident center stays in that pair. On a rainbow face, intersections of
# 0,1,2,3 such restrictions allow respectively 4,2,1,0 center colors.
fm = [sum(1<<v for v in f) for f in marks]
@lru_cache(None)
def all_fail(B):
    e = 2*len(marks)
    for f in fm:
        t = (f&B).bit_count()
        if t==3: return 0
        e -= t
    return 1<<e

@lru_cache(150000)
def extensions(P,B):
    # Every vertex of P must be rescued; every vertex of B must fail.
    if P==0: return all_fail(B)
    v = P & -P
    return extensions(P-v,B)-extensions(P-v,B|v)

pvals,cnt = np.unique(pairverts[stand],return_counts=True)
print("rainbow core orbits, standalone labeled core extensions, full labeled colorings:",
      len(C),int(stand.sum())*24,
      24*sum(int(n)*extensions(int(p),0) for p,n in zip(pvals,cnt)),flush=True)

perms = list(itertools.permutations(range(4)))
ren = {p:[sum(1<<p[i] for i in range(4) if m>>i&1) for m in range(16)] for p in perms}
terms = [(15,1),(3,-3),(6,-3),(1,2),(2,6)]
classes = [1,3,5,9,15]
def matrices(records):
    T = [np.zeros((20,20),dtype=object) for _ in terms]
    W = np.zeros((12,12),dtype=object)
    for (x,a,y,b,h),n in records.items():
        j = 5*y+classes.index(b)
        for i,prev in enumerate(classes):
            if (prev|a).bit_count()>=3:
                for k,(allow,_) in enumerate(terms):
                    if h & ~allow==0: T[k][5*x+i,j] += n
        for d,e in itertools.product(range(1,4),repeat=2):
            if (1|(1<<d)|a).bit_count()>=3 and b&(1<<e):
                W[3*x+d-1,3*y+e-1] += n
    return T,W

T = {}
W = None
for i,h in enumerate(rim):
    l,r = rim[i-1],rim[(i+1)%4]
    bd = (h,l,r)
    eligible = np.ones(len(C),bool)
    for v in U-set(bd): eligible &= pc[seen[:,v]]>=3
    keys = np.column_stack((pairverts,C[:,bd],cap[seen[:,bd]]))
    rows,counts = np.unique(keys[eligible],axis=0,return_counts=True)
    raw = Counter()
    bmask = sum(1<<v for v in bd)
    for row,n in zip(rows.tolist(),counts.tolist()):
        pairs,hc,x,y,hm,a,b = row
        flexible = pairs & bmask
        bad = flexible
        while True:
            rescued = flexible^bad
            z = extensions((pairs&~bmask)|rescued,bad)
            assert z>=0
            if z:
                masks = tuple(15 if rescued>>v&1 else m for v,m in zip(bd,(hm,a,b)))
                raw[(hc,x,y,*masks)] += n*z
            if bad==0: break
            bad = (bad-1)&flexible
    forward = Counter()
    for (hc,x,y,hm,a,b),n in raw.items():
        for p in perms:
            if p[hc]==0:
                t = ren[p]
                forward[p[x],t[a],p[y],t[b],t[hm]] += n
    rev = {(y,b,x,a,hm):n for (x,a,y,b,hm),n in forward.items()}
    for flip,rec in enumerate((forward,rev)):
        T[h,flip],w = matrices(rec)
        W = w if W is None else np.minimum(W,w)
    print("hub,left,right,private-pass pinned maps,records:",
          h,l,r,sum(forward.values()),len(forward),flush=True)

def ring(word):
    s = 0
    for j,(_,coef) in enumerate(terms):
        p = T[word[0]][j]
        for symbol in word[1:]: p = p @ T[symbol][j]
        s += coef*int(np.trace(p))
    return 4*s

for k in (5,7):
    necklaces = sorted({min(w[t:]+w[:t] for t in range(k))
                        for w in itertools.product(range(2),repeat=k)})
    for h in rim:
        rows = [(ring([(h,b) for b in w]),''.join(map(str,w))) for w in necklaces]
        print("k,order,hub,reps,zeros,distinct,min,max:",k,1+36*k,h,len(rows),
              sum(v==0 for v,w in rows),len({v for v,w in rows}),min(rows),max(rows),flush=True)

# Sufficient transitions for *any* of the eight oriented H sectors.
# Find common short walks based at the same state, visiting >=3 spoke colors.
for k in (3,4,5,7):
    start = 3
    paths = {(start,1<<(start//3)):(1,[start])}
    for _ in range(k):
        nxt = {}
        for (u,m),(n,path) in paths.items():
            for v,w in enumerate(W[u]):
                key = (v,m|(1<<(v//3)))
                val = n*w
                if val and val>nxt.get(key,(0,))[0]:
                    nxt[key]=(val,path+[v])
        paths=nxt
    best=max((q for (u,m),q in paths.items() if u==start and m.bit_count()>=3),default=None)
    print("H universal k,(labeled lower bound, (spoke color,promised color) walk):",
          k,(4*best[0],[(s//3,s%3+1) for s in best[1]]) if best else None,flush=True)
```

