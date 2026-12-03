```python
import itertools as I
from collections import Counter
from functools import lru_cache
from time import monotonic
import networkx as nx
from pysat.solvers import Solver

# Exact unbounded-depth subexperiment. Peel the cap backwards: adjoining two
# bare siblings to a recursive child transfers those same two vertices to the
# cap side of the cut. Allow a fresh arbitrary port permutation at every step.
T=monotonic()
O=tuple(I.permutations(range(3)))
ij=((0,1),(0,2),(1,2))
R=(1,1,2,3)
def enc(k,c,d): return 12*k+4*c+d
def K(t): return t//12
def C(t): return t//4%3
def D(t): return t%4
L=tuple(enc(k,c,d) for k in range(4) for c in ((0,) if k==2 else (1,2))
        for d in ((0,) if k==3 else (1,2,3)))
J={x:i for i,x in enumerate(L)}
N=len(L)
def idx(s): return (J[s[0]]*N+J[s[1]])*N+J[s[2]]
def dom(t,u): return K(t)==K(u) and C(t)>=C(u) and D(t)>=D(u)
def meet(t,u): return K(t)!=K(u) and C(t)+C(u)>=2 and D(t)+D(u)>=3
below={t:tuple(u for u in L if dom(t,u)) for t in L}
@lru_cache(None)
def down(s): return sum(1<<idx(u) for u in I.product(*(below[t] for t in s)))
def maximal(W):
    a=sorted(set(W),key=lambda s: -sum(C(t)+D(t) for t in s))
    cover=0; out=[]
    for s in a:
        if not (cover>>idx(s))&1:
            out.append(s); cover|=down(s)
    return tuple(sorted(out))
def satstates(g,p):
    ds=dict(nx.all_pairs_shortest_path_length(g))
    b=tuple(v for v in g if min(ds[x][v] for x in p)<=2)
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
            states.add(tuple(enc(a[x],min([2]+[ds[x][v] for v in b if a[v]==2]),
                                 min([3]+[ds[x][v] for v in b if a[v]==3])) for x in p))
    return maximal(states),tuple(tuple(min(2,ds[x][y]) for y in p) for x in p)
h=nx.petersen_graph(); p=tuple(sorted(h[0])); h.remove_node(0)
seeds=[('V',nx.empty_graph(1),(0,0,0)),('P',h,p)]
for i,g in enumerate(nx.graph_atlas_g()):
    p=tuple(v for v in g if g.degree(v)==2)
    if len(p)==3 and all(d in (2,3) for _,d in g.degree()) and nx.is_connected(g) and g.subgraph(p).number_of_edges():
        seeds.append((str(i),g,p))
raw=[satstates(g,p) for n,g,p in seeds]
bare=[enc(k,0 if k==2 else 2,0 if k==3 else 3) for k in range(4)]

# Input (l,r,e), new edges r-x, x-y, y-l. Output (e,x,y).
@lru_cache(None)
def move(s,el,er):
    l,r,e=s
    if K(l)==K(r)==3: return ()
    out=[]
    for x,y in I.permutations(bare,2):
        if not (meet(r,x) and meet(l,y)): continue
        if C(r)+C(y)<1 or C(l)+C(x)<1 or D(r)+D(y)<2 or D(l)+D(x)<2: continue
        def at(z,dr,dl,other):
            return enc(K(z),min(C(z),1+C(other),dr+C(r),dl+C(l)),
                            min(D(z),1+D(other),dr+D(r),dl+D(l)))
        ep=enc(K(e),min(C(e),1+er+C(x),1+el+C(y)),
                    min(D(e),1+er+D(x),1+el+D(y)))
        out.append((ep,at(x,1,2,y),at(y,2,1,x)))
    return tuple(out)
Gout=((0,2,2),(2,0,1),(2,1,0))
def extension(W,G,o):
    l,r,e=o
    return maximal(v for w in W for v in move((w[l],w[r],w[e]),G[e][l],G[e][r]))
def expand(g,p,o):
    l,r,e=(p[i] for i in o)
    h=g.copy(); x=max(g)+1; y=x+1
    h.add_edges_from(((r,x),(x,y),(y,l)))
    return h,(e,x,y)
g,p=seeds[1][1:]
W,G=raw[1]
for o in (O[0],O[3]):
    h,q=expand(g,p,o)
    a,d=satstates(h,q)
    assert a==extension(W,G,o) and d==Gout
    for v in O[:3]:
        h2,q2=expand(h,q,v)
        assert satstates(h2,q2)==(extension(a,d,v),Gout)
print("8 projected full-distance CNF cross-checks passed",flush=True)

# After the first step, all cap geometries are Gout. Swapping the ends of
# its unique adjacent pair is exactly its geometry-preserving port symmetry.
@lru_cache(None)
def mask(W):
    m=0
    for w in W: m|=down(w)
    return m
def orbit(W):
    S=tuple(sorted((e,y,x) for e,x,y in W))
    if mask(S)<mask(W): return S,(mask(S),mask(W))
    return W,(mask(W),mask(S))
# A smaller relation is a harder cap. Inclusion is preserved by every move.
base=extension(*raw[1],O[0])
x,ms=orbit(base)
db={ms[0]:(x,ms,(O[0],))}
for rnd in range(1,151):
    pool=dict(db)
    for W,ms,path in db.values():
        for o in O:
            v,mm=orbit(extension(W,Gout,o))
            pool.setdefault(mm[0],(v,mm,path+(o,)))
    hard={}; oriented=[]
    for m,rec in sorted(pool.items(),key=lambda z:z[0].bit_count()):
        if any((n&m)==n for n in oriented): continue
        hard[m]=rec; oriented.extend(set(rec[1]))
    print("stem round",rnd,"minimal caps",len(hard),"pre-prune",len(pool),
          "smallest relation",min(m.bit_count() for m in hard),"sec",round(monotonic()-T,1),flush=True)
    if set(hard)==set(db):
        print("ARBITRARY STEM LENGTH FIXED POINT",flush=True)
        break
    db=hard
    if monotonic()-T>200 or len(db)>1500:
        print("STOP BEFORE FIXED POINT",flush=True); break

def safe(a,b,ga,gb):
    if not all(meet(t,u) for t,u in zip(a,b)): return False
    for i,j in ij:
        for w,d in ((a,gb[i][j]),(b,ga[i][j])):
            if C(w[i])+C(w[j])+d<1 or D(w[i])+D(w[j])+d<2: return False
    return True
def orbit_seed(W,g,o):
    return [tuple(s[i] for i in o) for s in W],tuple(tuple(g[i][j] for j in o) for i in o)
# Also try all five unordered inductive low-only types from turn 10 as the
# bottom piece. Distinct low ports suffice; pessimistically allow adjacency.
lowhex=('3f-37-1f-00','00-ff-5f-00','3f-5f-ff-1f','00-77-5f-3f','ff-ff-77-57')
def lows(text):
    out=[]
    for p,h in enumerate(text.split('-')):
        b=int(h,16)
        for f in range(8):
            if (b>>f)&1:
                for k in range(2):
                    out.append(tuple(enc(s^k,1,1+((f>>i)&1)) for i,s in enumerate((0,p>>1,p&1))))
    return maximal(out)
allbottom=[(n,*r) for (n,g,p),r in zip(seeds,raw)]+[
    (h,lows(h),tuple(tuple(int(i!=j) for j in range(3)) for i in range(3))) for h in lowhex]
for name,W,g in allbottom:
    lo=10**6; bad=0
    for o in O:
        WW,gg=orbit_seed(W,g,o)
        for v,mm,path in db.values():
            cnt=sum(any(safe(a,b,Gout,gg) for b in WW) for a in v)
            lo=min(cnt,lo); bad+=not cnt
    print("bottom",name,"minimum compatible maximal cap words",lo,"failed cap/order pairs",bad)
```
