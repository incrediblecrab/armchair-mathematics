```python
import itertools as I
from collections import Counter
import networkx as nx
import numpy as np
from pysat.solvers import Solver

O = tuple(I.permutations(range(3)))
R = (1, 1, 2, 3)
pairs = ((0, 1), (0, 2), (1, 2))
def enc(k,c,d): return 12*k+4*c+d
def dec(t): return (t//12, t//4%3, t%4)
def dominates(t,u):
    k,c,d=dec(t); l,x,y=dec(u)
    return k==l and c>=x and d>=y

def exact(g,p):
    ds=dict(nx.all_pairs_shortest_path_length(g))
    b=tuple(v for v in g if min(ds[x][v] for x in p)<=2)
    cnf=[]
    for v in g:
        q=[4*v+c+1 for c in range(4)]
        cnf.append(q)
        cnf.extend([-a,-b_] for a,b_ in I.combinations(q,2))
        for w in g:
            if w>v:
                cnf.extend([-q[c],-(4*w+c+1)] for c,r in enumerate(R) if ds[v][w]<=r)
    states=set()
    with Solver(name='g4',bootstrap_with=cnf) as s:
        while s.solve():
            m=set(s.get_model())
            a={v:next(c for c in range(4) if 4*v+c+1 in m) for v in b}
            s.add_clause([-(4*v+c+1) for v,c in a.items()])
            states.add(tuple(enc(a[x],min([2]+[ds[x][v] for v in b if a[v]==2]),
                                      min([3]+[ds[x][v] for v in b if a[v]==3])) for x in p))
    geom=tuple(tuple(min(2,ds[x][y]) for y in p) for x in p)
    return states,geom

def maxima(S):
    by={}
    for s in S: by.setdefault(tuple(t//12 for t in s),[]).append(s)
    return {s for block in by.values() for s in block if not any(
        w!=s and all(dominates(t,u) for t,u in zip(w,s)) for w in block)}

p=nx.petersen_graph()
q=tuple(sorted(p[0])); p.remove_node(0)
seeds=[('V',nx.empty_graph(1),(0,0,0)),('P',p,q)]
for i,g in enumerate(nx.graph_atlas_g()):
    q=tuple(v for v in g if g.degree(v)==2)
    if len(q)==3 and all(d in (2,3) for _,d in g.degree()) and nx.is_connected(g) and g.subgraph(q).number_of_edges():
        seeds.append((str(i),g,q))

variants=[]; byseed=[]; caps=None
for name,g,p in seeds:
    s,d=exact(g,p)
    if name=='P':
        caps=sorted(s)
        assert all({tuple(a[i] for i in o) for a in s}==s for o in O)
        assert all(sum(t//12==3 for t in a)<=1 for a in s)
    mx=maxima(s); here=[]; seen=set()
    for o in O:
        W=tuple(sorted(tuple(a[i] for i in o) for a in mx))
        D=tuple(tuple(d[i][j] for j in o) for i in o)
        if (W,D) in seen: continue
        seen.add((W,D)); here.append(len(variants))
        variants.append((name,o,W,D))
    byseed.append(here)
print("oriented seed types",[(x[0],len(y)) for x,y in zip(seeds,byseed)],flush=True)

# Obligations for proving a parent can replace an oriented nonbare seed:
# every maximal simultaneous requirement of that seed, not three separate tests.
U=sorted(set.union(*(set(w) for n,o,w,d in variants if n!='V')))
idx={s:i for i,s in enumerate(U)}
need=[sum(1<<idx[s] for s in W) if n!='V' else 0 for n,o,W,D in variants]
masks=[[sum(1<<i for i,s in enumerate(U) if dominates(t,s[j])) for t in range(48)] for j in range(3)]
def one(t,u):
    k,c,d=dec(t); l,x,y=dec(u)
    return k!=l and c+x>=2 and d+y>=3
capmask=[[sum(1<<i for i,s in enumerate(caps) if one(t,s[j])) for t in range(48)] for j in range(3)]
def coverage(code,cache={}):
    if code not in cache:
        u,v,w=code//2304,code//48%48,code%48
        cache[code]=(masks[0][u]&masks[1][v]&masks[2][w],
                     capmask[0][u]&capmask[1][v]&capmask[2][w])
    return cache[code]

# Pair tests for paths using one join and paths using the other two joins.
# The routines distinguish a bare vertex (distance 0) from adjacent ports.
arr=[np.array(W,dtype=np.int32) for n,o,W,D in variants]
geo=[D for n,o,W,D in variants]
def c(x): return x//4%3
def d(x): return x%4
def k(x): return x//12
from functools import lru_cache
@lru_cache(None)
def ok(i,j,through):
    a=arr[i][:,1,None]; b=arr[j][None,:,0]  # clockwise direct join
    x=arr[i][:,0,None]; y=arr[j][None,:,1]  # anticlockwise two-join path
    return ((k(a)!=k(b)) & (c(a)+c(b)>=2) & (d(a)+d(b)>=3) &
            (c(x)+c(y)+through>=1) & (d(x)+d(y)+through>=2))
def parent(ids):
    gg=[geo[i] for i in ids]
    mid=[g[0][1] for g in gg]
    ok01=ok(ids[0],ids[1],mid[2]); ok12=ok(ids[1],ids[2],mid[0]); ok20=ok(ids[2],ids[0],mid[1])
    good=ok01[:,:,None]&ok12[None,:,:]&ok20.T[:,None,:]
    # Three joins can make a length-three path between distinct D ports
    # inside one child. Its two intermediate pieces must both be bare.
    for i in range(3):
        if mid[i]>0 and mid[(i+1)%3]==mid[(i+2)%3]==0:
            t=arr[ids[i]]
            keep=(k(t[:,0])!=3)|(k(t[:,1])!=3)
            sh=[1,1,1]; sh[i]=-1; good &= keep.reshape(sh)
    ix=np.nonzero(good)
    tt=[arr[x][j] for x,j in zip(ids,ix)]
    code=0
    for i in range(3):
        h=(i-1)%3; j=(i+1)%3
        e=tt[i][:,2]; l=tt[h][:,1]; r=tt[j][:,0]
        dl=1+gg[i][2][0]; dr=1+gg[i][2][1]
        cc=np.minimum(c(e),np.minimum(dl+c(l),dr+c(r)))
        dd=np.minimum(d(e),np.minimum(dl+d(l),dr+d(r)))
        if dl==1 and mid[h]==0: dd=np.minimum(dd,2+d(tt[j][:,1]))
        if dr==1 and mid[j]==0: dd=np.minimum(dd,2+d(tt[h][:,0]))
        code=48*code+12*k(e)+4*cc+dd
    # With distinct child copies, exposed ports are adjacent precisely when
    # both corresponding exposed ports coincide with their joining ports.
    dg=tuple(min(2,1+gg[i][2][1 if j==(i+1)%3 else 0]+gg[j][2][0 if j==(i+1)%3 else 1]) for i,j in pairs)
    return np.unique(code).tolist(),dg

@lru_cache(None)
def targets(dg):
    return [i for i,(name,o,W,D) in enumerate(variants) if name!='V' and all(v>=D[a][b] for v,(a,b) in zip(dg,pairs))]
stats=Counter(); unm=Counter(); samples=[]; least=999
for xyz in I.combinations_with_replacement(range(len(seeds)),3):
    for ids in I.product(*(byseed[v] for v in xyz)):
        codes,dg=parent(ids)
        sim=hits=0
        for code in codes:
            a,b=coverage(code); sim|=a; hits|=b
        h=hits.bit_count()
        rep=tuple((variants[i][0],variants[i][1]) for i in ids)
        if h<least: least=h; argmin=rep
        if not h:
            print("REBUILD AND VERIFY",rep,flush=True)
            raise SystemExit
        matches=[i for i in targets(dg) if need[i]&sim==need[i]]
        stats['cases']+=1
        stats['dominated' if matches else 'new']+=1
        if not matches:
            unm[xyz.count(0)]+=1
            if len(samples)<8: samples.append((rep,dg,len(codes),h))
print("one-level cap results",stats,"minimum extendible cap clearance words",least,"attained at",argmin)
print("undominated by #bare",unm,"first examples",samples)
print("labelled layouts covered including all cap orders",9**3*6**4)
```
