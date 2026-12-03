```python
import itertools as I
from collections import Counter
from functools import lru_cache
from time import monotonic
import networkx as nx
import numpy as np
from pysat.solvers import Solver

# Measure the antichain of *actually realizable* hard interfaces, rather than
# intersecting unrelated interfaces as in round 6. Keep a construction per type.
start=monotonic()
O=tuple(I.permutations(range(3)))
E=((0,1),(0,2),(1,2))
R=(1,1,2,3)
K=lambda t:t//12
C=lambda t:t//4%3
D=lambda t:t%4
L=tuple(12*k+4*c+d for k in range(4) for c in ((0,) if k==2 else (1,2))
        for d in ((0,) if k==3 else (1,2,3)))
li={v:i for i,v in enumerate(L)}
N=len(L)
def idx(s): return (li[s[0]]*N+li[s[1]])*N+li[s[2]]
def code(s): return (s[0]*48+s[1])*48+s[2]
def unc(z): return (z//2304,z//48%48,z%48)
def dom(t,u): return K(t)==K(u) and C(t)>=C(u) and D(t)>=D(u)
below={t:tuple(u for u in L if dom(t,u)) for t in L}
@lru_cache(None)
def down(s):
    return sum(1<<idx(u) for u in I.product(*(below[t] for t in s)))
@lru_cache(None)
def pd(z):
    s=unc(z)
    return tuple(down(tuple(s[i] for i in o)) for o in O)
def maximal(W):
    blocks={}
    for s in W: blocks.setdefault(tuple(map(K,s)),[]).append(s)
    return tuple(sorted(s for b in blocks.values() for s in b if not any(
        z!=s and all(dom(t,u) for t,u in zip(z,s)) for z in b)))

def satdata(g,p):
    ds=dict(nx.all_pairs_shortest_path_length(g))
    b=tuple(v for v in g if min(ds[x][v] for x in p)<=2)
    f=[]
    for v in g:
        q=[4*v+c+1 for c in range(4)]; f.append(q)
        f.extend([-x,-y] for x,y in I.combinations(q,2))
        for w in g:
            if w>v: f.extend([-q[c],-(4*w+c+1)] for c,r in enumerate(R) if ds[v][w]<=r)
    states=set(); raw=set()
    with Solver(name='g4',bootstrap_with=f) as s:
        while s.solve():
            m=set(s.get_model())
            a={v:next(c for c in range(4) if 4*v+c+1 in m) for v in b}
            raw.add(bytes(a.values()))
            s.add_clause([-(4*v+c+1) for v,c in a.items()])
            states.add(tuple(12*a[x]+4*min([2]+[ds[x][v] for v in b if a[v]==2])+
                                     min([3]+[ds[x][v] for v in b if a[v]==3]) for x in p))
    return states,tuple(tuple(min(2,ds[x][y]) for y in p) for x in p),raw
h=nx.petersen_graph(); p=tuple(sorted(h[0])); h.remove_node(0)
seeds=[('V',nx.empty_graph(1),(0,0,0)),('P',h,p)]
for i,g in enumerate(nx.graph_atlas_g()):
    p=tuple(v for v in g if g.degree(v)==2)
    if len(p)==3 and all(d in (2,3) for _,d in g.degree()) and nx.is_connected(g) and g.subgraph(p).number_of_edges():
        seeds.append((str(i),g,p))

A=[]; G=[]; names=[]; cats=[]; rawseed={}
def signatures(codes,g):
    m=[0]*6
    for z in codes:
        for i,v in enumerate(pd(z)): m[i]|=v
    # Bit j = corresponding pair has distance >=2. Distinct ports assumed.
    return tuple((m[t],sum((g[o[i]][o[j]]>=2)<<b for b,(i,j) in enumerate(E))) for t,o in enumerate(O))
catalog={}
def retain(orb,desc):
    key=min(orb)
    if key not in catalog: catalog[key]=(tuple(set(orb)),desc)
for n,g,p in seeds:
    W,d,raw=satdata(g,p); rawseed[n]=raw
    if n=='P': cap=W
    W=maximal(W)
    if n!='V': retain(signatures(tuple(map(code,W)),d),n)
    seen=set(); group=[]
    for o in O:
        w=tuple(sorted(tuple(s[i] for i in o) for s in W))
        gd=tuple(tuple(d[i][j] for j in o) for i in o)
        if (w,gd) not in seen:
            seen.add((w,gd)); group.append(len(A)); A.append(np.array(w,dtype=np.int32))
            G.append(gd); names.append((n,o))
    cats.append(group)

@lru_cache(None)
def ok(i,j,mid):
    a=A[i][:,1,None]; b=A[j][None,:,0]; x=A[i][:,0,None]; y=A[j][None,:,1]
    return ((K(a)!=K(b))&(C(a)+C(b)>=2)&(D(a)+D(b)>=3)&
            (C(x)+C(y)+mid>=1)&(D(x)+D(y)+mid>=2))
def compose(ids):
    gg=[G[i] for i in ids]; mid=[g[0][1] for g in gg]
    r,s,t=ids
    good=ok(r,s,mid[2])[:,:,None]&ok(s,t,mid[0])[None,:,:]&ok(t,r,mid[1]).T[:,None,:]
    for i in range(3):
        if mid[i]>0 and mid[(i+1)%3]==mid[(i+2)%3]==0:
            w=A[ids[i]]; sh=[1]*3; sh[i]=-1
            good &= ((K(w[:,0])!=3)|(K(w[:,1])!=3)).reshape(sh)
    ix=np.nonzero(good); w=[A[x][j] for x,j in zip(ids,ix)]; z=np.zeros(len(ix[0]),np.int32)
    for i in range(3):
        h=(i-1)%3; j=(i+1)%3
        a=w[i][:,2]; l=w[h][:,1]; r=w[j][:,0]
        dl=1+gg[i][2][0]; dr=1+gg[i][2][1]
        cc=np.minimum(C(a),np.minimum(dl+C(l),dr+C(r)))
        dd=np.minimum(D(a),np.minimum(dl+D(l),dr+D(r)))
        if dl==1 and mid[h]==0: dd=np.minimum(dd,2+D(w[j][:,1]))
        if dr==1 and mid[j]==0: dd=np.minimum(dd,2+D(w[h][:,0]))
        z=48*z+12*K(a)+4*cc+dd
    d=tuple(tuple(0 if i==j else min(2,1+gg[i][2][1 if j==(i+1)%3 else 0]+
                                          gg[j][2][0 if j==(i+1)%3 else 1]) for j in range(3)) for i in range(3))
    return np.unique(z).tolist(),d

for xyz in I.combinations_with_replacement(range(len(cats)),3):
    for ids in I.product(*(cats[i] for i in xyz)):
        zs,g=compose(ids)
        retain(signatures(zs,g),tuple(names[i] for i in ids))
print("one-level + nonbare seeds, unique behavioral types up to permutations",len(catalog),
      "seconds",round(monotonic()-start,1),flush=True)

# Compare full relations and several restrictions intended only for the parent
# interface. Restriction is NOT imposed retrospectively on the three seed joins.
univ=list(I.product(L,repeat=3))
def restrict(pred): return sum(1<<idx(s) for s in univ if pred(s))
modes=[('full',(1<<(N**3))-1),
       ('no-D',restrict(lambda s: all(K(t)!=3 for t in s))),
       ('at-most-one-high',restrict(lambda s: sum(K(t)>=2 for t in s)<=1)),
       ('low-or-one-C,D<=2',restrict(lambda s: sum(K(t)==2 for t in s)<=1 and all(K(t)!=3 and D(t)<=2 for t in s))),
       ('only-lows,D<=2',restrict(lambda s: all(K(t)<2 and D(t)<=2 for t in s)))]
# The full signature of the cap is S3-invariant. A nonbare parent has distinct
# ports and a cap with at most one D port cannot create a two-join conflict.
capok=restrict(lambda a:any(all(K(t)!=K(u) and C(t)+C(u)>=2 and D(t)+D(u)>=3 for t,u in zip(a,b)) for b in cap))
for mode,keep in modes:
    pool={}
    for orb,desc in catalog.values():
        orb=tuple(set((m&keep,g) for m,g in orb))
        pool.setdefault(min(orb),(orb,desc))
    minima=[]; oriented=[]; misses=0
    for (m,g),(orb,desc) in sorted(pool.items(),key=lambda item:(item[0][0].bit_count(),item[0][1].bit_count())):
        misses+=not bool(m&capok)
        if any((dg&g)==dg and (dm&m)==dm for dm,dg in oriented): continue
        minima.append((orb,desc)); oriented.extend(orb)
    print(mode,"unique",len(pool),"minimal unoriented",len(minima),"oriented",len(oriented),
          "cap misses",misses,"minimum sizes",Counter(m.bit_count()//50 for m,g in (min(a) for a,b in minima)),
          "smallest representative",minima[0][1],flush=True)

# Independent full-distance SAT on extreme representatives: verify all their
# cap orders by direct shortest-path checks, without the composition algebra.
def expand(desc):
    lookup={n:(g,p) for n,g,p in seeds}
    if isinstance(desc,str): return lookup[desc]
    h=nx.Graph(); q=[]
    for n,o in desc:
        g,p=lookup[n]; off=len(h); rel={v:off+i for i,v in enumerate(sorted(g))}
        h.add_nodes_from(rel.values()); h.add_edges_from((rel[v],rel[w]) for v,w in g.edges)
        q.append(tuple(rel[p[i]] for i in o))
    h.add_edges_from((q[i][1],q[(i+1)%3][0]) for i in range(3))
    return h,tuple(a[2] for a in q)
def closed(g,p,o):
    h,q=seeds[1][1:]; a=nx.convert_node_labels_to_integers(g,ordering='sorted')
    rel={v:len(a)+i for i,v in enumerate(sorted(h))}
    a.add_edges_from((rel[v],rel[w]) for v,w in h.edges)
    gm={v:i for i,v in enumerate(sorted(g))}
    a.add_edges_from((gm[x],rel[q[j]]) for x,j in zip(p,o))
    return a
def direct(g):
    ds=dict(nx.all_pairs_shortest_path_length(g)); f=[]
    for v in g:
        q=[4*v+c+1 for c in range(4)]; f.append(q)
        f.extend([-a,-b] for a,b in I.combinations(q,2))
        for w in g:
            if w>v: f.extend([-q[c],-(4*w+c+1)] for c,r in enumerate(R) if ds[v][w]<=r)
    with Solver(name='m22',bootstrap_with=f) as s:
        if not s.solve(): return None
        m=set(s.get_model())
    w=[next(c for c in range(4) if 4*v+c+1 in m) for v in range(len(g))]
    assert all(w[a]!=w[b] or ds[a][b]>R[w[a]] for a,b in I.combinations(g,2))
    return ''.join('ABCD'[c] for c in w)
items=sorted(catalog.items(),key=lambda kv:kv[0][0].bit_count())
for key,(_,desc) in (items[0],items[len(items)//2],items[-1]):
    g,p=expand(desc); ww=[direct(closed(g,p,o)) for o in O]
    print("full-distance cross-check",desc,"n",len(g)+9,"SAT",sum(w is not None for w in ww),"first",ww[0])
```
