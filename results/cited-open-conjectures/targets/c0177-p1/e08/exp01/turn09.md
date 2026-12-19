```python
import itertools as I, zlib, base64, json
from collections import Counter
import networkx as nx
import numpy as np
from pysat.solvers import Solver
from functools import lru_cache

O=tuple(I.permutations(range(3)))
K=lambda t:t//12
C=lambda t:t//4%3
D=lambda t:t%4
R=(1,1,2,3)
def dom(t,u): return K(t)==K(u) and C(t)>=C(u) and D(t)>=D(u)
def maximal(W):
    blocks={}
    for s in W: blocks.setdefault(tuple(map(K,s)),[]).append(s)
    return sorted(s for b in blocks.values() for s in b if not any(z!=s and all(dom(t,u) for t,u in zip(z,s)) for z in b))
def seedstates(g,p):
    ds=dict(nx.all_pairs_shortest_path_length(g)); b=sorted(v for v in g if min(ds[x][v] for x in p)<=2)
    f=[]
    for v in g:
        q=[4*v+c+1 for c in range(4)]
        f.append(q); f.extend([-x,-y] for x,y in I.combinations(q,2))
        for w in g:
            if w>v: f.extend([-q[c],-(4*w+c+1)] for c,r in enumerate(R) if ds[v][w]<=r)
    states=set()
    with Solver(name='g4',bootstrap_with=f) as s:
        while s.solve():
            m=set(s.get_model())
            a={v:next(c for c in range(4) if 4*v+c+1 in m) for v in b}
            s.add_clause([-(4*v+c+1) for v,c in a.items()])
            states.add(tuple(12*a[x]+4*min([2]+[ds[x][v] for v in b if a[v]==2])+
                                     min([3]+[ds[x][v] for v in b if a[v]==3]) for x in p))
    return maximal(states),tuple(tuple(min(2,ds[x][y]) for y in p) for x in p)
h=nx.petersen_graph(); p=tuple(sorted(h[0])); h.remove_node(0)
seeds=[('V',nx.empty_graph(1),(0,0,0)),('P',h,p)]
for i,g in enumerate(nx.graph_atlas_g()):
    p=tuple(v for v in g if g.degree(v)==2)
    if len(p)==3 and all(d in (2,3) for _,d in g.degree()) and nx.is_connected(g) and g.subgraph(p).number_of_edges():
        seeds.append((str(i),g,p))
raw=[(name,*seedstates(g,p)) for name,g,p in seeds]
print("reproducible seed maxima (name, profiles, truncated geometry) z85",
      base64.b85encode(zlib.compress(json.dumps(raw,separators=(',',':')).encode(),9)).decode(),flush=True)

# Keep complete low/low/low interfaces up to a swap of A and B. Index a
# contract by its relative low signs and subset of ports needing D-distance >=2.
def lowbit(a):
    if any(K(t)>1 for t in a): return 0
    pat=(K(a[1])^K(a[0]))*2+(K(a[2])^K(a[0]))
    far=sum((D(t)>=2)<<i for i,t in enumerate(a))
    return sum(1<<(8*pat+i) for i in range(8) if i&far==i)
A=[]; G=[]; cats=[]; labels=[]
low0={}
for name,W,d in raw:
    gg=[]; seen=set(); low0[name]=0
    for s in W: low0[name]|=lowbit(s)
    for o in O:
        w=tuple(sorted(tuple(s[i] for i in o) for s in W)); gd=tuple(tuple(d[i][j] for j in o) for i in o)
        if (w,gd) not in seen:
            seen.add((w,gd)); gg.append(len(A)); A.append(np.array(w,dtype=np.int32)); G.append(gd); labels.append((name,o))
    cats.append(gg)
def show(m):
    return [format((m>>(8*i))&255,'02x') for i in range(4)]
for n,m in low0.items(): print("seed low signatures",n,show(m))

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
@lru_cache(None)
def perm(z):
    s=(z//2304,z//48%48,z%48)
    return tuple(lowbit(tuple(s[i] for i in o)) for o in O)
catalog={}; only=Counter()
for xyz in I.combinations_with_replacement(range(len(cats)),3):
    for ids in I.product(*(cats[i] for i in xyz)):
        mm=[0]*6
        for z in compose(ids):
            for i,v in enumerate(perm(z)): mm[i]|=v
        for m,o in zip(mm,O): catalog.setdefault(m,(tuple(labels[i] for i in ids),o))
        if not mm[0]: only[xyz]+=1
print("composites without all-low",only,"unique oriented low masks",len(catalog))
def minima(items):
    ans=[]
    for m in sorted(set(items),key=int.bit_count):
        if not any(x&m==x for x in ans): ans.append(m)
    return ans
mins=minima(set(catalog)-{0})
print("nonempty minimal low interfaces",len(mins))
for m in mins[:30]: print("min",show(m),catalog[m])

# Restricted simulation algebra for ALL-LOW terminal colours. D needs one
# unit of clearance supplied by at least one end, and C never conflicts.
# The same rule is valid even for coincident ports (there is no high port).
def maximal_low(m):
    s=[]
    for p in range(4):
        b=(m>>(8*p))&255
        for f in range(8):
            if b>>f&1 and not any(b>>(f|(1<<i))&1 for i in range(3) if not f>>i&1):
                s.append((p,f))
    return s
@lru_cache(None)
def joins(a,b,c):
    out=0
    for (p,f),(q,g),(r,h) in I.product(maximal_low(a),maximal_low(b),maximal_low(c)):
        if not ((f&2 or g&1) and (g&2 or h&1) and (h&2 or f&1)): continue
        # Left sign of first child is fixed to A. Join right to next left.
        left1=1^(p>>1); left2=left1^1^(q>>1)
        if left2^(r>>1)!=1: continue
        e0=p&1; e1=left1^(q&1); e2=left2^(r&1)
        pat=2*(e0^e1)+(e0^e2)
        far=((f>>2)&1)|((g>>1)&2)|(h&4)
        out|=sum(1<<(8*pat+i) for i in range(8) if i&far==i)
    return out
closedset=set(mins)
for rnd in range(1,5):
    xs=minima(closedset)
    print("all-low induction round",rnd,"minimal oriented types",len(xs),flush=True)
    if len(xs)>230: break
    bad=0; ex=None; nexts=set()
    for a,b,c in I.product(xs,repeat=3):
        t=joins(a,b,c)
        if not t:
            bad+=1
            if ex is None: ex=(a,b,c)
        else: nexts.add(t)
        if bad>100: break
    print("empty outputs",bad,"first empty",None if ex is None else list(map(show,ex)),"nonempty types seen",len(nexts))
    if bad: break
    nz=set(minima(nexts|closedset))
    if nz==set(xs):
        print("LOW FIXED POINT"); break
    closedset=nz
```
