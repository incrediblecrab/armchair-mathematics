```python
import itertools as I
from functools import lru_cache, reduce
from operator import or_
from time import monotonic
from collections import Counter
import networkx as nx
import numpy as np
from pysat.solvers import Solver

# Try to certify arbitrary, nonuniform recursion, retaining C clearance and
# high-port options. Merge only after checking whether a parent already
# simulates a known type. An unsuccessful merge is not a graph obstruction.
O=tuple(I.permutations(range(3))); E=((0,1),(0,2),(1,2)); R=(1,1,2,3)
K=lambda t:t//12
C=lambda t:t//4%3
D=lambda t:t%4
L=tuple(12*k+4*c+d for k in range(4) for c in ((0,) if k==2 else (1,2))
        for d in ((0,) if k==3 else (1,2,3)))
U=list(I.product(L,repeat=3)); ix={s:i for i,s in enumerate(U)}
def dom(t,u): return K(t)==K(u) and C(t)>=C(u) and D(t)>=D(u)
def meet(t,u): return K(t)!=K(u) and C(t)+C(u)>=2 and D(t)+D(u)>=3
below={t:[u for u in L if dom(t,u)] for t in L}
@lru_cache(None)
def down(s): return sum(1<<ix[u] for u in I.product(*(below[t] for t in s)))
up=[sum(1<<ix[s[:i]+(u,)+s[i+1:]] for i in range(3) for u in L if dom(u,s[i])
        and D(u)+C(u)==D(s[i])+C(s[i])+1) for s in U]
@lru_cache(maxsize=1000)
def maximal(m):
    return tuple(s for i,s in enumerate(U) if m>>i&1 and not m&up[i])
def mask(W): return reduce(or_,map(down,W),0)
def geom(g,p):
    return tuple(tuple(min(2,nx.shortest_path_length(g,x,y)) for y in p) for x in p)
def seed(g,p):
    ds=dict(nx.all_pairs_shortest_path_length(g)); b=[v for v in g if min(ds[x][v] for x in p)<=2]
    f=[]
    for v in g:
        q=[4*v+c+1 for c in range(4)]; f.append(q)
        f.extend([-x,-y] for x,y in I.combinations(q,2))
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
    return m,geom(g,p)
p=nx.petersen_graph(); q=tuple(sorted(p[0])); p.remove_node(0)
S={'V':seed(nx.empty_graph(1),(0,0,0)),'P':seed(p,q)}
for j,g in enumerate(nx.graph_atlas_g()):
    q=tuple(v for v in g if g.degree(v)==2)
    if len(q)==3 and all(d in (2,3) for _,d in g.degree()) and nx.is_connected(g) and g.subgraph(q).size():
        S[str(j)]=seed(g,q)
cap=maximal(S['P'][0])
assert all(sum(K(t)==3 for t in w)<=1 for w in cap)
capok=sum(1<<i for i,s in enumerate(U) if any(all(meet(t,u) for t,u in zip(s,b)) for b in cap))
def gp(d,o): return tuple(tuple(d[i][j] for j in o) for i in o)
def gg(d): return sum((d[i][j]>=2)<<k for k,(i,j) in enumerate(E))
A=[]; G=[]; M=[]
@lru_cache(None)
def reg(m,g):
    j=len(A); A.append(np.array(maximal(m),dtype=np.int16).reshape((-1,3))); G.append(g); M.append(m)
    return j
@lru_cache(None)
def variants(m,g):
    W=maximal(m)
    return tuple(sorted({reg(mask(tuple(w[i] for i in o) for w in W),gp(g,o)) for o in O}))
@lru_cache(maxsize=12000)
def ok(i,j,mid):
    a=A[i][:,1,None]; b=A[j][None,:,0]; x=A[i][:,0,None]; y=A[j][None,:,1]
    return ((K(a)!=K(b))&(C(a)+C(b)>=2)&(D(a)+D(b)>=3)&
            (C(x)+C(y)+mid>=1)&(D(x)+D(y)+mid>=2))
@lru_cache(None)
def pd(z):
    s=z//2304,z//48%48,z%48
    return tuple(down(tuple(s[i] for i in o)) for o in O)
@lru_cache(maxsize=3000)
def comp(ids):
    r,s,t=ids; g=[G[j] for j in ids]; mid=[d[0][1] for d in g]
    good=ok(r,s,mid[2])[:,:,None]&ok(s,t,mid[0])[None,:,:]&ok(t,r,mid[1]).T[:,None,:]
    for i in range(3):
        if mid[i]>0 and mid[(i+1)%3]==mid[(i+2)%3]==0:
            a=A[ids[i]]; sh=[1]*3; sh[i]=-1
            good &= ((K(a[:,0])!=3)|(K(a[:,1])!=3)).reshape(sh)
    sel=np.nonzero(good); w=[A[j][k] for j,k in zip(ids,sel)]
    z=np.zeros(len(sel[0]),np.int32)
    for i in range(3):
        h=(i-1)%3; j=(i+1)%3
        e=w[i][:,2]; l=w[h][:,1]; r=w[j][:,0]; dl=1+g[i][2][0]; dr=1+g[i][2][1]
        cc=np.minimum(C(e),np.minimum(dl+C(l),dr+C(r)))
        dd=np.minimum(D(e),np.minimum(dl+D(l),dr+D(r)))
        if dl==1 and mid[h]==0: dd=np.minimum(dd,2+D(w[j][:,1]))
        if dr==1 and mid[j]==0: dd=np.minimum(dd,2+D(w[h][:,0]))
        z=48*z+12*K(e)+4*cc+dd
    mm=[0]*6
    for v in np.unique(z).tolist():
        for i,k in enumerate(pd(v)): mm[i]|=k
    d=tuple(tuple(0 if i==j else min(2,1+g[i][2][int(j==(i+1)%3)]+g[j][2][int(i==(j+1)%3)])
                  for j in range(3)) for i in range(3))
    return tuple(mm),d

# A bucket key uses geometry and which relative low words are possible.
# The stored object is the intersection of full DOWNWARD relations, never
# the union. Thus every profile in it is guaranteed by each represented piece.
lo=[ix[tuple(12*c+5 for c in (0,b,d))] for b,d in I.product(range(2),repeat=2)]
@lru_cache(maxsize=4096)
def low(m): return sum(((m>>i)&1)<<j for j,i in enumerate(lo))
def proof(names,seconds):
    start=monotonic(); buckets={}; memo=set()
    primitive=[variants(*S[n]) for n in names]
    for rnd in range(20):
        cats=primitive+[variants(m,d) for m,d in buckets.values()]
        tgt={j:set() for j in range(8)}
        for cat in cats:
            for i in cat:
                if G[i][0][1]==0: continue
                need=gg(G[i])
                for j in tgt:
                    if j&need==need: tgt[j].add(M[i])
        tgt={j:sorted(ms,key=int.bit_count) for j,ms in tgt.items()}
        new=dict(buckets); tested=merge=0
        for xyz in I.combinations_with_replacement(range(len(cats)),3):
            for ids in I.product(*(cats[i] for i in xyz)):
                if ids in memo: continue
                if tested%100==0 and monotonic()-start>seconds:
                    print(names,"budget stop round",rnd,"buckets",len(buckets),"completed transitions",len(memo),flush=True)
                    return
                mm,d=comp(ids); tested+=1
                if not any((t&mm[0])==t for t in tgt[gg(d)]):
                    keys=[(gg(gp(d,o)),low(m)) for m,o in zip(mm,O)]
                    key=min(keys)
                    for h,k in enumerate(keys):
                        if k!=key: continue
                        md=gp(d,O[h])
                        if key in new:
                            old,od=new[key]; assert md==od
                            new[key]=(old&mm[h],md)
                        else: new[key]=(mm[h],md)
                    if not new[key][0]&capok:
                        print(names,"abstraction loses cap",rnd,key,"mask size",new[key][0].bit_count(),
                              "input category indices",xyz,"(not UNSAT)",flush=True)
                        return
                    merge+=1
                memo.add(ids)
        print(names,"round",rnd,"fresh transitions",tested,"not simulated",merge,
              "buckets",len(new),"min nonprimitive requirements",min((m.bit_count() for m,d in new.values()),default=None),
              "sec",round(monotonic()-start,1),flush=True)
        if new==buckets:
            print("ALL DEPTHS CERTIFIED",names,"except bare root control",flush=True); return
        buckets=new
for names,sec in [(('V','P','7'),50),(('P','43','572','574','576','577','578'),75),
                  (tuple(S),110)]:
    proof(names,sec)
```
