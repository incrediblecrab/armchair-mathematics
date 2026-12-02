```python
import itertools as it
from collections import Counter
import numpy as np
import networkx as nx

# This run is self-contained; no artifacts are assumed to survive between turns.
E = [(i,j) for i,j in it.combinations(range(6),2) if i%3!=j%3 and j>=3]
P = list(it.combinations(range(3),2))
lengths = (1,2,3,4,5,8)
colors = [i for i in range(128) if i.bit_count()==3]
pc = np.array([i.bit_count() for i in range(128)],dtype=np.uint8)
def key(x,y,z):
    return (((pc[x&y].astype(np.int32)*4+pc[x&z])*4+pc[y&z])*4+pc[x&y&z])
reps = {}
for b,c in it.product(colors,repeat=2):
    reps.setdefault(int(key(7,b,c)),(7,b,c))
corners = [reps[k] for k in sorted(reps)]
assert len(corners)==35
q = list(np.array(list(it.product(colors,repeat=3)),dtype=np.uint8).T)
S = np.zeros(4**9,dtype=np.uint64)
for r,A in enumerate(corners):
    V = list(A)+q
    code = np.zeros(len(q[0]),dtype=np.int32)
    for i,j in E:
        code = 4*code+pc[V[i]&V[j]]
    S[code] |= np.uint64(1<<r)
S = S.reshape((4,)*9)
for axis in range(9):
    x = np.moveaxis(S,axis,0)
    S = np.moveaxis(np.stack([np.bitwise_or.reduce([x[t] for t in ts],axis=0)
          for ts in ((0,),(2,3),(0,1),(1,2,3),(0,1,2),(0,1,2,3))]),0,axis)
S = np.ascontiguousarray(S)
G = nx.Graph(E)
idx = {e:i for i,e in enumerate(E)}
L = [np.array(lengths,dtype=np.uint8).reshape((1,)*i+(6,)+(1,)*(8-i)) for i in range(9)]
def pids(p):
    return tuple(idx[tuple(sorted(e))] for e in zip(p,p[1:]))
shape = (6,)*9
good = np.ones(shape,dtype=bool)
cycles = set()
for i,j in E:
    G.remove_edge(i,j)
    for p in nx.all_simple_paths(G,i,j):
        cycles.add(tuple(sorted(pids(p+[i]))))
    G.add_edge(i,j)
for cyc in cycles:
    d = sum(L[e] for e in cyc)
    good &= (d>=9)|((d&1)==0)
metric = np.zeros(shape,dtype=np.uint16)
for i,j in P:
    ev = np.full(shape,8,dtype=np.uint8)
    od = np.full(shape,7,dtype=np.uint8)
    for p in nx.all_simple_paths(G,i,j):
        d = sum(L[e] for e in pids(p))
        np.minimum(ev,np.where((d&1)==0,d,8),out=ev)
        np.minimum(od,np.where((d&1)==1,d,7),out=od)
    metric = metric*12+3*((ev-2)//2)+(od-3)//2
sf,mf,gf = S.ravel(),metric.ravel(),good.ravel()
states = {}
for lo in range(0,len(sf),6**6):
    hi = lo+6**6
    take = np.flatnonzero(gf[lo:hi])
    keys = (mf[lo:hi][take].astype(np.uint64)<<np.uint64(35)) | sf[lo:hi][take]
    u,first,cnt = np.unique(keys,return_index=True,return_counts=True)
    for z,rep,n in zip(u.tolist(),(lo+take[first]).tolist(),cnt.tolist()):
        if z in states:
            states[z][1] += n
        else:
            states[z] = [rep,n]
mask = (1<<35)-1
rows = sorted((z>>35,z&mask,rep,n) for z,(rep,n) in states.items())
def distances(m):
    return tuple(x for d in (m//144,(m//12)%12,m%12)
                 for x in (2+2*(d//3),3+2*(d%3)))
D = {m:distances(m) for m,s,r,n in rows}
def dominates(a,b):
    m,s,_,_ = a
    v,t,_,_ = b
    return (s&t)==s and all(x>=y for x,y in zip(D[m],D[v]))
front = [i for i,b in enumerate(rows)
         if not any(i!=j and dominates(a,b) for j,a in enumerate(rows))]
assert all(any(dominates(rows[j],b) for j in front) for b in rows)
def metricmask(d):
    return sum(1<<r for r,A in enumerate(corners) if all(
        2*(3-(A[i]&A[j]).bit_count())<=e and 1+2*(A[i]&A[j]).bit_count()<=o
        for (i,j),e,o in zip(P,d[::2],d[1::2])))
def pairs_only(s):
    allowed = [{(a[i]&a[j]).bit_count() for r,a in enumerate(corners) if s>>r&1}
               for i,j in P]
    return sum(1<<r for r,a in enumerate(corners)
               if all((a[i]&a[j]).bit_count() in t for (i,j),t in zip(P,allowed)))
print("cap rows, front, represented eligible labeled caps",len(rows),len(front),sum(a[3] for a in rows))
print("front by mask size",sorted(Counter(rows[j][1].bit_count() for j in front).items()))
for title,indices in (("all",range(len(rows))),("front",front)):
    hist = Counter()
    for j in indices:
        m,s,_,_ = rows[j]
        b,a = metricmask(D[m]),pairs_only(s)
        assert s&~a==0 and a&~b==0
        hist[(s==a,a==b)] += 1
    print(title,"(mask equals pair projection, pair projection equals metric mask):",sorted(hist.items()))

# Reduce the front by simultaneous corner permutations for diagnostic output only.
perms = list(it.permutations(range(3)))
rk = {int(key(*a)):r for r,a in enumerate(corners)}
def canonical(m,s):
    ds = dict(zip(P,zip(D[m][::2],D[m][1::2])))
    orb = []
    for p in perms:
        d = tuple(x for i,j in P for x in ds[tuple(sorted((p[i],p[j])))])
        t = sum(1<<rk[int(key(*(a[i] for i in p)))] for r,a in enumerate(corners) if s>>r&1)
        orb.append((d,t))
    return min(orb)
classes = {}
for j in front:
    m,s,rep,n=rows[j]
    classes.setdefault(canonical(m,s),j)
print("front modulo corner permutations",len(classes))
for j in sorted(classes.values(), key=lambda j:(rows[j][1].bit_count(),j))[:24]:
    m,s,rep,n=rows[j]
    print("D",D[m],"#allowed / pair / metric",s.bit_count(),pairs_only(s).bit_count(),
          metricmask(D[m]).bit_count(),"private L",tuple(lengths[int(t)] for t in np.unravel_index(rep,shape)))

# Verify the three distinct-face orbits and prepare size estimates for an exact central search.
F1=(0,1,2)
F2=[(0,1,5),(0,4,5),(3,4,5)]
edges=[(i,j) for i,j in it.combinations(range(6),2) if i%3!=j%3]
orb = np.full(256,255,dtype=np.uint8)
for r,a in enumerate(corners):
    orb[key(*a)]=r
counts=Counter()
records=[set() for _ in F2]
for r,A in enumerate(corners):
    V=list(A)+q
    code=np.zeros(len(q[0]),dtype=np.uint64)
    for i,j in edges:
        code=code*4+pc[V[i]&V[j]]
    for h,f in enumerate(F2):
        sr=orb[key(*(V[i] for i in f))]
        assert np.all(sr<35)
        u=np.unique((code*35+r)*35+sr)
        counts[h]+=len(u)
        records[h].update((u%1225).tolist())
print("center edge order",edges)
for h,f in enumerate(F2):
    print("faces",F1,f,"unique center records",counts[h],"orbit pairs",len(records[h]))
```
