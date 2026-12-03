```python
import itertools as I
from collections import Counter
from functools import lru_cache
import networkx as nx
import numpy as np
from pysat.solvers import Solver

# Does the all-low invariant from turn 9 still work when primitive seeds
# can occur at arbitrary depths, not just at the leaves of a uniform tree?
O=tuple(I.permutations(range(3)))
R=(1,1,2,3)
K=lambda t:t//12
C=lambda t:t//4%3
D=lambda t:t%4
def enc(k,c,d): return 12*k+4*c+d
def dom(t,u): return K(t)==K(u) and C(t)>=C(u) and D(t)>=D(u)
def maximal(W):
    blocks={}
    for s in set(W): blocks.setdefault(tuple(map(K,s)),[]).append(s)
    return tuple(sorted(s for b in blocks.values() for s in b if not any(
        z!=s and all(dom(t,u) for t,u in zip(z,s)) for z in b)))
def seedstates(g,p):
    ds=dict(nx.all_pairs_shortest_path_length(g))
    b=tuple(v for v in g if min(ds[x][v] for x in p)<=2)
    f=[]
    for v in g:
        q=[4*v+c+1 for c in range(4)]
        f.append(q); f.extend([-x,-y] for x,y in I.combinations(q,2))
        for w in g:
            if w>v: f.extend([-q[c],-(4*w+c+1)] for c,r in enumerate(R) if ds[v][w]<=r)
    W=set()
    with Solver(name='g4',bootstrap_with=f) as s:
        while s.solve():
            m=set(s.get_model())
            a={v:next(c for c in range(4) if 4*v+c+1 in m) for v in b}
            s.add_clause([-(4*v+c+1) for v,c in a.items()])
            W.add(tuple(enc(a[x],min([2]+[ds[x][v] for v in b if a[v]==2]),
                                 min([3]+[ds[x][v] for v in b if a[v]==3])) for x in p))
    return maximal(W),tuple(tuple(min(2,ds[x][y]) for y in p) for x in p)
h=nx.petersen_graph(); p=tuple(sorted(h[0])); h.remove_node(0)
seeds=[('V',nx.empty_graph(1),(0,0,0)),('P',h,p)]
for i,g in enumerate(nx.graph_atlas_g()):
    p=tuple(v for v in g if g.degree(v)==2)
    if len(p)==3 and all(d in (2,3) for _,d in g.degree()) and nx.is_connected(g) and g.subgraph(p).number_of_edges():
        seeds.append((str(i),g,p))
raw=[(n,*seedstates(g,p)) for n,g,p in seeds]
cap=raw[1][1]

def lowstates(m):
    for p in range(4):
        b=(m>>(8*p))&255
        for f in range(8):
            if (b>>f)&1 and all(not (b>>(f|(1<<i)))&1 for i in range(3) if not (f>>i)&1):
                for a in range(2):
                    yield tuple(enc(k^a,1,1+((f>>i)&1)) for i,k in enumerate((0,p>>1,p&1)))
def bit(s):
    if any(K(t)>1 for t in s): return 0
    p=2*(K(s[0])^K(s[1]))+(K(s[0])^K(s[2]))
    f=sum(int(D(t)>=2)<<i for i,t in enumerate(s))
    return sum(1<<(8*p+j) for j in range(8) if j&f==j)
def hex4(m): return '-'.join(f'{(m>>(8*i))&255:02x}' for i in range(4))
@lru_cache(None)
def orientations(m):
    W=tuple(lowstates(m))
    def one(o):
        t=0
        for s in W: t|=bit(tuple(s[i] for i in o))
        return t
    return tuple(one(o) for o in O)
def minima(ms):
    out=[]
    for m in sorted(set(ms),key=lambda m:(m.bit_count(),m)):
        if not any(t&m==t for t in out): out.append(m)
    return out

A=[]; G=[]; labels=[]
@lru_cache(None)
def register(w,g):
    i=len(A); A.append(np.array(w,dtype=np.int16).reshape((-1,3))); G.append(g)
    return i
def category(name,W,g):
    ids=set()
    for o in O:
        # Only words exposing a low colour enter an all-low parent signature.
        w=maximal(tuple(s[i] for i in o) for s in W if K(s[o[2]])<2)
        gd=tuple(tuple(g[i][j] for j in o) for i in o)
        j=register(w,gd); ids.add(j)
        while len(labels)<=j: labels.append(None)
        if labels[j] is None: labels[j]=(name,o)
    return tuple(sorted(ids))
cats=[category(n,W,g) for n,W,g in raw]
@lru_cache(None)
def ok(i,j,mid):
    a=A[i][:,1,None]; b=A[j][None,:,0]; x=A[i][:,0,None]; y=A[j][None,:,1]
    return ((K(a)!=K(b))&(C(a)+C(b)>=2)&(D(a)+D(b)>=3)&
            (C(x)+C(y)+mid>=1)&(D(x)+D(y)+mid>=2))
# downwards-closed far subsets, indexed by relative signs and achieved far mask.
tab=np.array([sum(1<<(8*p+t) for t in range(8) if t&f==t) for p in range(4) for f in range(8)],np.uint32)
@lru_cache(None)
def combine(r,s,t):
    ids=(r,s,t); gg=[G[i] for i in ids]; mid=[g[0][1] for g in gg]
    good=ok(r,s,mid[2])[:,:,None]&ok(s,t,mid[0])[None,:,:]&ok(t,r,mid[1]).T[:,None,:]
    for i in range(3):
        if mid[i]>0 and mid[(i+1)%3]==mid[(i+2)%3]==0:
            w=A[ids[i]]; sh=[1]*3; sh[i]=-1
            good &= ((K(w[:,0])!=3)|(K(w[:,1])!=3)).reshape(sh)
    ix=np.nonzero(good)
    if not len(ix[0]): return 0
    w=[A[x][j] for x,j in zip(ids,ix)]
    f=0; signs=[K(a[:,2]) for a in w]
    for i in range(3):
        far=(D(w[i][:,2])>=2)
        if gg[i][2][0]==0: far &= K(w[(i-1)%3][:,1])!=3
        if gg[i][2][1]==0: far &= K(w[(i+1)%3][:,0])!=3
        f=f+(far.astype(np.int16)<<i)
    p=2*(signs[0]^signs[1])+(signs[0]^signs[2])
    return int(np.bitwise_or.reduce(tab[8*p+f]))
def allorders(ms):
    return {t for m in ms for t in orientations(m)}
def outputs(types):
    for xyz in I.combinations_with_replacement(range(len(types)),3):
        for ids in I.product(*(types[i] for i in xyz)):
            yield xyz,ids,combine(*ids)
def capcount(m):
    W=tuple(lowstates(m))
    return sum(any(all(K(t)!=K(u) and C(t)+C(u)>=2 and D(t)+D(u)>=3 for t,u in zip(a,b))
                   for a in W) for b in cap)
m0={m for _,_,m in outputs(cats)}
assert 0 in m0
base=minima(allorders(m0-{0}))
geo=tuple(tuple(int(i!=j) for j in range(3)) for i in range(3))
def abstract(ms):
    reps=sorted({min(orientations(m)) for m in ms})
    return reps,[category(hex4(m),tuple(lowstates(m)),geo) for m in reps]
old=base
while True:
    reps,ac=abstract(old)
    out=allorders({m for _,_,m in outputs(ac)})
    new=minima(set(old)|out)
    if set(old)==set(new): break
    assert 0 not in new
    old=new
print("bottom oriented minima",len(base),"inductive oriented minima",len(old),
      "unoriented",len(ac),"minimum cap hits",min(map(capcount,old)),
      "cap-hit histogram",Counter(map(capcount,old)),flush=True)
for m in reps: print("invariant type",hex4(m),"cap hits",capcount(m))

# Pessimistically allow any two distinct ports in an abstract child to be
# adjacent. This only causes extra rejections, not false successes.
types=cats+ac
summary=Counter(); fails=Counter(); failmin={}; missing=set()
for xyz,ids,m in outputs(types):
    n=sum(i>=len(cats) for i in xyz)
    if not n: continue
    mts=orientations(m)
    good=any((m&t)==t for t in old)
    status='invariant' if good else ('cap-only' if capcount(m) else 'no-low-cap')
    summary[n,status]+=1
    if not good:
        tag=tuple(seeds[i][0] if i<len(cats) else '*' for i in xyz)
        fails[tag]+=1
        failmin.setdefault(tag,(tuple(labels[i] for i in ids),hex4(m)))
        missing.update(mts)
print("mixed compositions",summary,"by offending child types",fails)
for tag in list(failmin)[:20]: print("example",tag,failmin[tag])
print("minimal positive new masks",list(map(hex4,minima(missing-{0})))[:30],"contains empty",0 in missing)
```

