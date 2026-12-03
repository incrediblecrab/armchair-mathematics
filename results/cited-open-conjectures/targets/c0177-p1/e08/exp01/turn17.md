```python
import itertools as I
from collections import Counter, defaultdict
from functools import lru_cache, reduce
from operator import or_
from time import monotonic
import networkx as nx
import numpy as np
from pysat.solvers import Solver

# Enlarge the adjacent-port census. Test whether each new seed can replace
# a previously tested seed while keeping the ENTIRE outside colouring fixed.
T=monotonic()
O=tuple(I.permutations(range(3))); E=((0,1),(0,2),(1,2)); R=(1,1,2,3)
K=lambda t:t//12
C=lambda t:t//4%3
D=lambda t:t%4
L=tuple(12*k+4*c+d for k in range(4) for c in ((0,) if k==2 else (1,2))
        for d in ((0,) if k==3 else (1,2,3)))
def meet(t,u): return K(t)!=K(u) and C(t)+C(u)>=2 and D(t)+D(u)>=3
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
def barefits(s,g):
    for k,(i,j) in enumerate(E):
        if C(s[i])+C(s[j])==0: return False
        d=D(s[i])+D(s[j])
        if d==0 or (d==1 and not (g>>k)&1): return False
    return any(all(meet(t,u) for u in s) for t in (11,23,27,44))
bv=sum(1<<j for j,(s,g) in enumerate(outside) if barefits(s,g))
assert bv.bit_count()==1542
def flip(s): return tuple(t+12 if K(t)==0 else t-12 if K(t)==1 else t for t in s)

def profiles(g,p):
    ds=dict(nx.all_pairs_shortest_path_length(g)); f=[]
    var=lambda v,c:4*v+c+1
    for v in g:
        q=[var(v,c) for c in range(4)]; f.append(q)
        f.extend([-a,-b] for a,b in I.combinations(q,2))
        for w in g:
            if w>v: f.extend([-q[c],-var(w,c)] for c,r in enumerate(R) if ds[v][w]<=r)
    # h(i,c,k) iff the distance from port i to colour c is at least k.
    h={}; top=4*(max(g)+1)
    for i,x in enumerate(p):
        for c,r in ((2,2),(3,3)):
            for k in range(1,r+1):
                top+=1; h[i,c,k]=top
                near=[var(w,c) for w in g if ds[x][w]<k]
                f.extend([-top,-w] for w in near); f.append(near+[top])
    with Solver(name='g4',bootstrap_with=f) as s:
        while s.solve():
            m=set(s.get_model())
            a=tuple(12*next(c for c in range(4) if var(x,c) in m)+
                    4*sum(h[i,2,k] in m for k in (1,2))+
                    sum(h[i,3,k] in m for k in (1,2,3)) for i,x in enumerate(p))
            # Block both downward cones. A weaker state of the same colour
            # word cannot admit any outside colouring rejected by this one.
            for u in {a,flip(a)}:
                cl=[-var(x,K(t)) for x,t in zip(p,u)]
                for i,t in enumerate(u):
                    if C(t)<2: cl.append(h[i,2,C(t)+1])
                    if D(t)<3: cl.append(h[i,3,D(t)+1])
                s.add_clause(cl)
            yield a,flip(a)

def geom(g,p): return sum(g.has_edge(p[i],p[j])<<k for k,(i,j) in enumerate(E))
def per(s,o): return tuple(s[i] for i in o)
P=nx.petersen_graph(); pp=tuple(sorted(P[0])); P.remove_node(0)
old=[('P',P,pp)]
for i,g in enumerate(nx.graph_atlas_g()):
    p=tuple(v for v in g if g.degree(v)==2)
    if len(p)==3 and all(d in (2,3) for _,d in g.degree()) and nx.is_connected(g) and geom(g,p):
        old.append((str(i),g,p))
targets={'V':{bv}}
for n,g,p in old:
    W={s for pair in profiles(g,p) for s in pair}
    targets[n]={reduce(or_,(dualword(per(s,o)) for s in W),0)&okin[geom(g,per(p,o))] for o in O}
    if n=='P':
        cap=sum(1<<i for i,(s,adj) in enumerate(outside) if adj==0 and s in W)
assert not cap&bv
# Prefer passing a NONBARE comparison; a bare comparison suffices below a
# composed root, but on its own must be tested separately against the cap.
tests=[(s,n) for n,ss in targets.items() if n!='V' for s in ss]+[(bv,'V')]

def key(g):
    a=nx.to_numpy_array(g,nodelist=sorted(g),dtype=np.int64)
    w=a; diag=[]
    for j in range(2,10):
        w=w@a
        if j>=3: diag.append(w.diagonal().tolist())
    return tuple(sorted(zip(*diag)))
def unique(gs):
    bins=defaultdict(list)
    for g in gs:
        b=bins[key(g)]
        if not any(nx.is_isomorphic(g,h) for h in b): b.append(g)
    return [g for b in bins.values() for g in b]
def larger(old,n,bases):
    for g in old:
        for (u,v),(x,y) in I.combinations(g.edges(),2):
            h=g.copy(); h.remove_edges_from(((u,v),(x,y)))
            h.add_edges_from(((u,n-2),(v,n-2),(x,n-1),(y,n-1),(n-2,n-1)))
            yield h
        for v in g:
            a,b,c=g[v]; h=g.copy()
            h.remove_edges_from(((v,b),(v,c)))
            h.add_edges_from(((v,n-2),(v,n-1),(n-2,n-1),(n-2,b),(n-1,c)))
            yield h
    # Bridge two once-subdivided connected cubic bases.
    for a in range(4,n-5,2):
        b=n-2-a
        if a>b or a not in bases or b not in bases: continue
        for g,h in I.product(bases[a],bases[b]):
            for (u,v),(x,y) in I.product(g.edges,h.edges):
                z=nx.disjoint_union(g,h); z.remove_edges_from(((u,v),(a+x,a+y)))
                z.add_edges_from(((u,n-2),(v,n-2),(a+x,n-1),(a+y,n-1),(n-2,n-1)))
                yield z
def rooted_reps(g):
    p={v:tuple(sorted(g[v])) for v in g}
    keep=set(v for v in g if geom(g,p[v]))
    if not keep: return []
    orbits={x:{x} for x in keep}
    for a in nx.algorithms.isomorphism.GraphMatcher(g,g).isomorphisms_iter():
        for x in keep: orbits[x].add(a[x])
    return [(v,len(os)) for v,os in orbits.items() if v==min(os)]
bases={4:[nx.complete_graph(4)]}
for n in (6,8,10,12,14):
    if monotonic()-T>180: break
    bases[n]=unique(larger(bases[n-2],n,bases))
    print("order",n,"nonisomorphic generated cubic bases",len(bases[n]),"elapsed",round(monotonic()-T,1),flush=True)
    stats=Counter(); cmp=Counter(); hard=[]; worst=0; ex=None
    for g in bases[n]:
        for v,weight in rooted_reps(g):
            p=tuple(sorted(g[v])); h=g.copy(); h.remove_node(v)
            if not nx.is_connected(h): continue
            stats['rooted types']+=1; stats['deletions']+=weight
            j=geom(h,p); m=0; count=0; hit=None
            for a,b in profiles(h,p):
                m|=(dualword(a)|dualword(b))&okin[j]; count+=1
                if m&cap:
                    hit=next((name for t,name in tests if t&m==t),None)
                    if hit is not None: break
            if count>worst: worst=count; ex=(nx.to_graph6_bytes(g,header=False).strip().decode(),v)
            if not m&cap:
                print("CAP CANDIDATE NEEDS DIRECT CNF",nx.to_graph6_bytes(g,header=False),v,p,flush=True)
                raise SystemExit
            if hit is None: hard.append((m,nx.to_graph6_bytes(g,header=False).strip().decode(),v))
            else: cmp[hit]+=1
        if monotonic()-T>255: break
    hm=[]
    for m,code,v in sorted(hard,key=lambda x:x[0].bit_count()):
        if not any(s&m==s for s,_,_ in hm): hm.append((m,code,v))
    print("finished bases",bases[n].index(g)+1,"of",len(bases[n]),"counts",stats,
          "first successful seed comparisons",cmp,"not simulated",len(hard),
          "oriented residual minima",len(hm),"first hard representatives",[(c,v,m.bit_count()) for m,c,v in hm[:6]],
          "most SAT iterations",worst,ex,"elapsed",round(monotonic()-T,1),flush=True)
    if monotonic()-T>255: break
```
