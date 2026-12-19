```python
import itertools as I
from functools import lru_cache, reduce
from operator import or_
from time import monotonic
from collections import Counter
import networkx as nx
import numpy as np
from pysat.solvers import Solver

# A bare vertex may be used as an INTERNAL comparison even though it fails
# at the Petersen cap. Never reduce the root: test its three reduced children
# against the cap instead. Account for a D at distance 0 and 1 from adjacent
# outside ports being the SAME vertex when the comparison piece is bare.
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
def satseed(g,p):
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
S={'V':satseed(nx.empty_graph(1),(0,0,0)),'P':satseed(p,q)}
for j,g in enumerate(nx.graph_atlas_g()):
    q=tuple(v for v in g if g.degree(v)==2)
    if len(q)==3 and all(d in (2,3) for _,d in g.degree()) and nx.is_connected(g) and g.subgraph(q).size():
        S[str(j)]=satseed(g,q)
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
assert not bv&capmask
def dual(W,d): return reduce(or_,map(dualword,W),0)&okin[adj(d)]
def orient(W,o): return tuple(sorted(tuple(s[i] for i in o) for s in W))
A=[]; G=[]; lab=[]
@lru_cache(None)
def reg(W,d):
    j=len(A); A.append(np.array(W,dtype=np.int16).reshape((-1,3))); G.append(d); lab.append(None)
    return j
def variants(W,d,name):
    cat=[]
    for o in O:
        j=reg(orient(W,o),gp(d,o))
        if lab[j] is None: lab[j]=(name,o)
        if j not in cat: cat.append(j)
    return tuple(cat)
@lru_cache(maxsize=6000)
def ok(i,j,mid):
    a=A[i][:,1,None]; b=A[j][None,:,0]; x=A[i][:,0,None]; y=A[j][None,:,1]
    return ((K(a)!=K(b))&(C(a)+C(b)>=2)&(D(a)+D(b)>=3)&
            (C(x)+C(y)+mid>=1)&(D(x)+D(y)+mid>=2))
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
    return tuple((v//2304,v//48%48,v%48) for v in np.unique(z).tolist()),d
@lru_cache(None)
def perword(w): return tuple(dualword(tuple(w[i] for i in o)) for o in O)
def allm(W,d):
    p=[0]*6
    for s in W:
        for i,k in enumerate(perword(s)): p[i]|=k
    return tuple(m&okin[adj(gp(d,o))] for m,o in zip(p,O))
def record(W,d,n):
    mm=(bv,) if n=='V' else allm(W,d)
    return (min(mm),tuple(set(mm)),W,d,n)
def minimize(candidates):
    seen=set(); oriented=[]; keep=[]
    for rec in sorted(candidates,key=lambda v:(v[0].bit_count(),v[0])):
        key,mm,W,d,n=rec
        if key in seen: continue
        seen.add(key)
        if any(m&key==m for m in oriented): continue
        oriented.extend(mm); keep.append(rec)
    return keep,oriented
print("bare-accepted outside tests",bv.bit_count(),"out of",len(outside))
print("seed tests accepted/missing relative to bare",
      [(n, len(outside) if n=='V' else dual(w,d).bit_count(),
        0 if n=='V' else (bv&~dual(w,d)).bit_count()) for n,(w,d) in S.items()],flush=True)
def run(names,budget):
    start=monotonic()
    rec,oriented=minimize(record(*S[n],n) for n in names)
    print("starting representatives",[r[4] for r in rec],flush=True)
    done=set()
    for rnd in range(1,20):
        cats=[variants(w,d,n) for _,_,w,d,n in rec]
        fresh={}; hits=Counter(); lo=10**9
        for xyz in I.combinations_with_replacement(range(len(cats)),3):
            for ids in I.product(*(cats[i] for i in xyz)):
                if ids in done: continue
                if len(done)%64==0 and monotonic()-start>budget:
                    print("budget stop",rnd,"real representatives",len(rec),"fresh unresolved types",len(fresh),
                          "completed transitions",len(done),flush=True); return
                done.add(ids)
                W,d=compose(ids); m=dual(W,d); lo=min(lo,(m&capmask).bit_count())
                if not m&capmask:
                    print("EXPLICIT FULL-DISTANCE CNF NEEDED",tuple(lab[i] for i in ids),flush=True); return
                if bv&m==bv and 'V' in names: hits['bare comparison']+=1; continue
                if any(t&m==t for t in oriented):
                    hits['other comparison']+=1; continue
                mm=allm(W,d); key=min(mm); hits['not previously simulated']+=1
                if key not in fresh:
                    fresh[key]=(key,tuple(set(mm)),mx(W),d,tuple(lab[i] for i in ids))
        nr,ori=minimize(list(fresh.values())+rec)
        print(names,"round",rnd,"minimal actual types",len(nr),"oriented",len(ori),"counts",dict(hits),
              "min cap matches mod low swap",lo,"time",round(monotonic()-start,1),flush=True)
        if {v[0] for v in nr}=={v[0] for v in rec}:
            print("ALL DEPTHS covered with root left unreduced",names,
                  "representatives",[(v[4],len(v[2])) for v in nr[:20]],flush=True); return
        rec,oriented=nr,ori
run(tuple(S),145)
run(('V','P','7'),90)
run(('V','P'),30)
```
