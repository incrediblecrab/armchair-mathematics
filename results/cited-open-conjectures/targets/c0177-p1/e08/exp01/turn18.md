```python
import itertools as I
from functools import lru_cache, reduce
from operator import or_
from collections import Counter
from time import monotonic
import networkx as nx
import numpy as np
from pysat.solvers import Solver

# Compare with the five inductive low interfaces by OUTSIDE acceptance.
# Unlike their inside interfaces, these can be simulated by high port colours.
# Each comparison is an actual (possibly disconnected) restricted fragment:
# three separate paths C--port--x--y. Colour port k, and use (D,1-k) or
# (1-k,D) at (x,y) to realize requested D-distance 1 or 2 exactly.
T=monotonic(); O=tuple(I.permutations(range(3))); E=((0,1),(0,2),(1,2))
K=lambda t:t//12
C=lambda t:t//4%3
D=lambda t:t%4
L=tuple(12*k+4*c+d for k in range(4) for c in ((0,) if k==2 else (1,2))
        for d in ((0,) if k==3 else (1,2,3)))
def meet(t,u): return K(t)!=K(u) and C(t)+C(u)>=2 and D(t)+D(u)>=3
def dom(t,u): return K(t)==K(u) and C(t)>=C(u) and D(t)>=D(u)
def mx(W):
    blocks={}
    for s in set(W): blocks.setdefault(tuple(map(K,s)),[]).append(s)
    return tuple(sorted(s for b in blocks.values() for s in b if not any(
        z!=s and all(dom(t,u) for t,u in zip(z,s)) for z in b)))
def seed(g,p):
    ds=dict(nx.all_pairs_shortest_path_length(g)); b=sorted(v for v in g if min(ds[x][v] for x in p)<=2)
    f=[]
    for v in g:
        q=[4*v+c+1 for c in range(4)]; f.append(q)
        f.extend([-x,-y] for x,y in I.combinations(q,2))
        for w in g:
            if w>v: f.extend([-q[c],-(4*w+c+1)] for c,r in enumerate((1,1,2,3)) if ds[v][w]<=r)
    W=set()
    with Solver(name='g4',bootstrap_with=f) as s:
        while s.solve():
            m=set(s.get_model())
            a={v:next(c for c in range(4) if 4*v+c+1 in m) for v in b}
            s.add_clause([-(4*v+c+1) for v,c in a.items()])
            W.add(tuple(12*a[x]+4*min([2]+[ds[x][v] for v in b if a[v]==2])+
                                     min([3]+[ds[x][v] for v in b if a[v]==3]) for x in p))
    return mx(W),tuple(tuple(min(2,ds[x][y]) for y in p) for x in p)
p=nx.petersen_graph(); q=tuple(sorted(p[0])); p.remove_node(0)
S={'V':seed(nx.empty_graph(1),(0,0,0)),'P':seed(p,q)}
for j,g in enumerate(nx.graph_atlas_g()):
    q=tuple(v for v in g if g.degree(v)==2)
    if len(q)==3 and all(d in (2,3) for _,d in g.degree()) and nx.is_connected(g) and g.subgraph(q).size():
        S[str(j)]=seed(g,q)
def gp(d,o): return tuple(tuple(d[i][j] for j in o) for i in o)
def adj(d): return sum((d[i][j]==1)<<k for k,(i,j) in enumerate(E))
def dm(s): return sum((K(s[i])==K(s[j])==3)<<k for k,(i,j) in enumerate(E))
def local(s,j):
    if not j: return True
    i,k=E[j.bit_length()-1]; a,b=s[i],s[k]
    return K(a)!=K(b) and abs(C(a)-C(b))<=1 and abs(D(a)-D(b))<=1
outside=[(s,g) for s in I.product(L,repeat=3)
         if next((K(t) for t in s if K(t)<2),0)==0
         for g in (0,1,2,4) if local(s,g)]
one=[{t:sum(1<<j for j,(s,g) in enumerate(outside) if meet(t,s[i])) for t in L} for i in range(3)]
okout=[sum(1<<j for j,(s,g) in enumerate(outside) if not d&g) for d in range(8)]
okin=[sum(1<<j for j,(s,g) in enumerate(outside) if not d&dm(s)) for d in range(8)]
@lru_cache(None)
def dualword(s): return one[0][s[0]]&one[1][s[1]]&one[2][s[2]]&okout[dm(s)]
cap=set(S['P'][0])
capmask=sum(1<<j for j,(s,g) in enumerate(outside) if not g and s in cap)
def bareok(s,g):
    for k,(i,j) in enumerate(E):
        if C(s[i])+C(s[j])==0: return False
        d=D(s[i])+D(s[j])
        if d==0 or (d==1 and not (g>>k)&1): return False
    return any(all(meet(t,u) for t,u in zip(a,s)) for a in S['V'][0])
bv=sum(1<<j for j,(s,g) in enumerate(outside) if bareok(s,g))
def dual(W,d): return reduce(or_,map(dualword,W),0)&okin[adj(d)]
A=[]; G=[]; M=[]; lab=[]
@lru_cache(None)
def reg(W,d):
    j=len(A); A.append(np.array(W,dtype=np.int16).reshape((-1,3))); G.append(d); lab.append(None)
    M.append(bv if d[0][1]==0 else dual(W,d))
    return j
def variants(W,d,name):
    cat=[]
    for o in O:
        j=reg(tuple(sorted(tuple(s[i] for i in o) for s in W)),gp(d,o))
        if lab[j] is None: lab[j]=(name,o)
        if j not in cat: cat.append(j)
    return tuple(cat)
@lru_cache(maxsize=6000)
def ok(i,j,mid):
    a=A[i][:,1,None]; b=A[j][None,:,0]; x=A[i][:,0,None]; y=A[j][None,:,1]
    return ((K(a)!=K(b))&(C(a)+C(b)>=2)&(D(a)+D(b)>=3)&
            (C(x)+C(y)+mid>=1)&(D(x)+D(y)+mid>=2))
@lru_cache(maxsize=4096)
def compose(ids):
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
    d=tuple(tuple(0 if i==j else min(2,1+g[i][2][int(j==(i+1)%3)]+g[j][2][int(i==(j+1)%3)])
                  for j in range(3)) for i in range(3))
    W=tuple((v//2304,v//48%48,v%48) for v in np.unique(z).tolist())
    return dual(W,d),W,d
gd2=((0,2,2),(2,0,2),(2,2,0))
texts=('3f-37-1f-00','00-ff-5f-00','3f-5f-ff-1f','00-77-5f-3f','ff-ff-77-57')
def lows(text):
    W=[]
    for p,h in enumerate(text.split('-')):
        b=int(h,16)
        for f in range(8):
            if b>>f&1:
                for a in range(2):
                    W.append(tuple(12*(k^a)+5+((f>>i)&1) for i,k in enumerate((0,p>>1,p&1))))
    return mx(W)
CATS={n:variants(w,d,n) for n,(w,d) in S.items()}
CATS.update({x:variants(lows(x),gd2,x) for x in texts})
def prune(cats):
    take=[]; ms=[]
    for a in sorted(set(cats),key=lambda a:(M[a[0]].bit_count(),a)):
        if any(m&M[a[0]]==m for m in ms): continue
        take.append(a); ms.extend(M[i] for i in a)
    return take
for n,ids in CATS.items():
    print("type",n,"outside acceptance",M[ids[0]].bit_count(),"simulated low types",
          [x for x in texts if any(M[i]&M[ids[0]]==M[i] for i in CATS[x])])
def transitions(cats):
    for xyz in I.combinations_with_replacement(range(len(cats)),3):
        yield from I.product(*(cats[i] for i in xyz))
def run(names,budget,extras=texts):
    start=monotonic()
    cats=prune([CATS[n] for n in names+tuple(extras)])
    done=set()
    for rnd in range(1,8):
        ms={M[i] for cat in cats for i in cat}; fresh={}; stats=Counter(); arg=None; worst=1000
        for ids in transitions(cats):
            if ids in done: continue
            if len(done)%128==0 and monotonic()-start>budget:
                print("budget stop",rnd,"completed",len(done),"remaining discoveries",len(fresh),flush=True); return
            done.add(ids)
            m,w,d=compose(ids); h=(m&capmask).bit_count()
            if h<worst: worst=h; arg=tuple(lab[i] for i in ids)
            if not h:
                print("reference composition misses cap (may be restricted)",arg,flush=True); return
            if any(t&m==t for t in ms): stats['simulated']+=1; continue
            stats['unresolved']+=1
            if m not in fresh: fresh[m]=(w,d,tuple(lab[i] for i in ids))
        print("experiment",names,"round",rnd,"references",len(cats),"oriented",len(ms),
              "transitions",stats,"worst cap hits",worst,"seconds",round(monotonic()-start,1),flush=True)
        if not fresh:
            print("ALL DEPTHS CERTIFIED",names,"generators",[(lab[a[0]][0],len(a)) for a in cats],flush=True); return
        cand=[]; added=[]
        for m,(w,d,n) in sorted(fresh.items(),key=lambda z:z[0].bit_count()):
            if any(t&m==t for t in added): continue
            a=variants(mx(w),d,n)
            added.extend(M[i] for i in a); cand.append(a)
        cats=prune(cats+cand)
run(tuple(S),85)
run(tuple(n for n in S if n!='V'),70)
run(('V','P','7'),50)
run(('V','7'),35)
```
