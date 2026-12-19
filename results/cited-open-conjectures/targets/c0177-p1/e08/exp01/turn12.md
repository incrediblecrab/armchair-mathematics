```python
import itertools as I
from functools import lru_cache, reduce
from collections import Counter
import operator, time
import networkx as nx
import numpy as np
from pysat.solvers import Solver

# Resolve the quantifier gap in turn 8: the one missed triple was a triple
# of lower bounds. Checking just its representative does not cover its supersets.
T=time.monotonic()
O=tuple(I.permutations(range(3))); R=(1,1,2,3)
K=lambda t:t//12
C=lambda t:t//4%3
D=lambda t:t%4
L=tuple(12*k+4*c+d for k in range(4) for c in ((0,) if k==2 else (1,2))
        for d in ((0,) if k==3 else (1,2,3)))
U=list(I.product(L,repeat=3)); ui={u:i for i,u in enumerate(U)}
def bits(x):
    while x:
        b=x&-x; yield b.bit_length()-1; x^=b
def dom(t,u): return K(t)==K(u) and C(t)>=C(u) and D(t)>=D(u)
def meet(t,u): return K(t)!=K(u) and C(t)+C(u)>=2 and D(t)+D(u)>=3
below={t:tuple(u for u in L if dom(t,u)) for t in L}
@lru_cache(None)
def down(s): return sum(1<<ui[u] for u in I.product(*(below[t] for t in s)))
up=[sum(1<<ui[s[:i]+(t,)+s[i+1:]] for i in range(3) for t in L
        if dom(t,s[i]) and C(t)+D(t)==C(s[i])+D(s[i])+1) for s in U]
@lru_cache(None)
def maxima(m): return tuple(U[i] for i in bits(m) if not up[i]&m)
def pack(s): return (s[0]*48+s[1])*48+s[2]
@lru_cache(None)
def pd(z):
    s=z//2304,z//48%48,z%48
    return tuple(down(tuple(s[i] for i in o)) for o in O)
def satstates(g,p):
    ds=dict(nx.all_pairs_shortest_path_length(g))
    b=tuple(v for v in g if min(ds[x][v] for x in p)<=2); f=[]
    for v in g:
        q=[4*v+c+1 for c in range(4)]
        f.append(q); f.extend([-x,-y] for x,y in I.combinations(q,2))
        for w in g:
            if w>v: f.extend([-q[c],-(4*w+c+1)] for c,r in enumerate(R) if ds[v][w]<=r)
    m=0
    with Solver(name='g4',bootstrap_with=f) as s:
        while s.solve():
            model=set(s.get_model())
            a={v:next(c for c in range(4) if 4*v+c+1 in model) for v in b}
            s.add_clause([-(4*v+c+1) for v,c in a.items()])
            m|=down(tuple(12*a[x]+4*min([2]+[ds[x][v] for v in b if a[v]==2])+
                                     min([3]+[ds[x][v] for v in b if a[v]==3]) for x in p))
    return m,tuple(tuple(min(2,ds[x][y]) for y in p) for x in p)
h=nx.petersen_graph(); p=tuple(sorted(h[0])); h.remove_node(0)
seeds=[('V',nx.empty_graph(1),(0,0,0)),('P',h,p)]
for i,g in enumerate(nx.graph_atlas_g()):
    p=tuple(v for v in g if g.degree(v)==2)
    if len(p)==3 and all(d in (2,3) for _,d in g.degree()) and nx.is_connected(g) and g.subgraph(p).number_of_edges():
        seeds.append((str(i),g,p))
A=[]; G=[]; cats=[]; labels=[]; pool={}; seedmask={}
def keep(zs,desc):
    mm=[0]*6
    for z in zs:
        for i,v in enumerate(pd(z)): mm[i]|=v
    for m,o in zip(mm,O): pool.setdefault(m,(desc,o))
for name,g,p in seeds:
    m,gd=satstates(g,p); seedmask[name]=m; W=maxima(m)
    if name!='V': keep(map(pack,W),name)
    cat=[]; seen=set()
    for o in O:
        w=tuple(sorted(tuple(s[i] for i in o) for s in W)); d=tuple(tuple(gd[i][j] for j in o) for i in o)
        if (w,d) not in seen:
            seen.add((w,d)); cat.append(len(A)); A.append(np.array(w,dtype=np.int32)); G.append(d); labels.append((name,o))
    cats.append(cat)
@lru_cache(None)
def ok(i,j,mid):
    a=A[i][:,1,None]; b=A[j][None,:,0]; x=A[i][:,0,None]; y=A[j][None,:,1]
    return ((K(a)!=K(b))&(C(a)+C(b)>=2)&(D(a)+D(b)>=3)&
            (C(x)+C(y)+mid>=1)&(D(x)+D(y)+mid>=2))
def compose(ids):
    gg=[G[i] for i in ids]; mid=[g[0][1] for g in gg]; r,s,t=ids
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
    return np.unique(z).tolist()
for xyz in I.combinations_with_replacement(range(len(cats)),3):
    for ids in I.product(*(cats[i] for i in xyz)):
        keep(compose(ids),tuple(labels[i] for i in ids))

def minima(ms):
    out=[]
    for m in sorted(set(ms),key=lambda m:(m.bit_count(),m)):
        if not any(t&m==t for t in out): out.append(m)
    return out
small=sum(1<<i for i,s in enumerate(U) if all(K(t)!=3 and D(t)<=2 for t in s) and sum(K(t)==2 for t in s)<=1)
tri=seedmask['7']&small
old=minima(m&small for m in pool)
other=set(old)-{tri}
assert len(old)==171 and tri in old
res=[m for m in pool if not any((m&t)==t for t in other)]
assert all((m&tri)==tri for m in res)
hard=minima(res)
print("oriented full pool",len(pool),"triangle-only-dominated restricted signatures",
      len({m&small for m in res}),"full signatures",len(res),"full minimal",len(hard),flush=True)

# Distinct ports on all four pieces: if at most one port ANYWHERE is D,
# two-join paths are harmless, even assuming all distinct ports adjacent.
# No restriction on D vertices that are not ports.
atmost1=sum(1<<i for i,s in enumerate(U) if sum(K(t)==3 for t in s)<=1)
nod=sum(1<<i for i,s in enumerate(U) if all(K(t)!=3 for t in s))
cap=maxima(seedmask['P']&nod)
def find(X,Y,Z):
    for q in range(3):
        ws=[maxima(m&(atmost1 if i==q else nod)) for i,m in enumerate((X,Y,Z))]
        if any(not w for w in ws): return None
        for b in cap:
            a,c,d=([s for s in w if meet(s[2],t)] for w,t in zip(ws,b))
            for s in a:
                last=[v for v in d if meet(v[1],s[0])]
                if not last: continue
                for t in c:
                    if meet(s[1],t[0]):
                        for v in last:
                            if meet(t[1],v[0]): return s,t,v,b
    return None

# A recursively split box of full minimal relations. Intersecting signatures
# gives simultaneous requirements guaranteed for every layout in the box.
nodes=[]; kids={}
def node(M):
    i=len(nodes); nodes.append((tuple(M),reduce(operator.and_,M))); return i
def split(i):
    if i not in kids:
        ms=nodes[i][0]; assert len(ms)>1
        # Similar interfaces kept together; exactness does not depend on order.
        ms=sorted(ms,key=lambda m:(ms[0]^m).bit_count()); j=len(ms)//2
        kids[i]=node(ms[:j]),node(ms[j:])
    return kids[i]
root=node(hard); stack=[(root,root,root)]
stats=Counter(); covered=0; miss=None; example=None
while stack:
    ids=stack.pop()
    ms=[nodes[i][1] for i in ids]
    w=find(*ms)
    if w is not None:
        stats['certified boxes']+=1
        covered+=len(nodes[ids[0]][0])*len(nodes[ids[1]][0])*len(nodes[ids[2]][0])
        if example is None: example=w
    else:
        pos=max(range(3),key=lambda j:len(nodes[ids[j]][0]))
        if len(nodes[ids[pos]][0])==1:
            miss=tuple(pool[m] for m in ms); break
        stats['splits']+=1
        for j in split(ids[pos]): stack.append(ids[:pos]+(j,)+ids[pos+1:])
    if time.monotonic()-T>220: break
print("residual box proof",dict(stats),"covered ordered minimal triples",covered,"of",len(hard)**3,
      "unprocessed boxes",len(stack),"miss",miss,"first joint witness codes",example,flush=True)
if covered==len(hard)**3:
    print("depth <=2 COMPLETE including supersets of the unique restricted miss;",
          "syntactic layouts with a composed root",(9+9**3*6**3)**3*6**4)
```
