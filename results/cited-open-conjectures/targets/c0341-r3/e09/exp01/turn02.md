```python
from pathlib import Path
from types import ModuleType
from collections import Counter
import itertools as it
import random
import time

# Load by pathname: the sandbox's script directory need not be its cwd.
path = Path.cwd() / "ico_hull_3_8_exp.py"
h = ModuleType("ico_hull")
if path.is_file():
    exec(compile(path.read_text(), str(path), "exec"), h.__dict__)
else:
    src = r'''
import itertools as it
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
ix = {e:i for i,e in enumerate(E)}
def edge(u,v): return ix[tuple(sorted((u,v)))]
AUT = sorted({tuple(edge(a[u],a[v]) for u,v in E)
              for a in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()})
def cycles(s,path):
    for v in G[path[-1]]:
        if v<=s or v in path or any(v in G[w] for w in path[1:-1]): continue
        q=path+[v]
        if len(q)>=3 and v in G[s]:
            if q[1]<v: yield tuple(edge(a,b) for a,b in zip(q,q[1:]+[s]))
        elif len(q)<9:
            yield from cycles(s,q)
C=sorted(c for s in G for c in cycles(s,[s]))
def patterns(n,t):
    out=set()
    for div in it.combinations(range(1,t),n-1):
        a=(0,)+div+(t,)
        L=[b-c for b,c in zip(a[1:],a)]
        if max(L)<=8: out.add(tuple((9-x)//2 if x%2 else x//2 for x in L))
    return out
BAD={n:set().union(*(patterns(n,t) for t in (3,5,7) if t>=n)) for n in range(3,10)}
TIGHT={n:patterns(n,9)-BAD[n] for n in range(3,10)}
def eligible(p):
    return min(p)>=1 and max(p)<=4 and all(tuple(p[i] for i in c) not in BAD[len(c)] for c in C)
def canonU(U): return min(tuple(sorted(a[i] for i in U)) for a in AUT)
def strata(prev):
    return sorted({canonU(tuple(U)+(i,)) for U in prev for i in range(30) if i not in U})
def bip(U):
    g=nx.Graph(); g.add_edges_from(E[i] for i in U)
    return nx.is_bipartite(g)
def var(i,x): return 3*i+x
def profile_solver(U,sym=True):
    U=frozenset(U); s=Solver(name="g4"); add=s.add_clause; new=90
    for i in range(30):
        if i not in U:
            vs=[var(i,x) for x in (1,2,3)]
            add(vs)
            for x,y in it.combinations(vs,2): add([-x,-y])
    why=[[] for _ in E]
    for c in C:
        n=len(c); loc=[j for j,i in enumerate(c) if i not in U]
        def ok(q): return all((d==4)==(i in U) for i,d in zip(c,q))
        for q in BAD[n]:
            if ok(q): add([-var(c[j],q[j]) for j in loc])
        for q in sorted(TIGHT[n]):
            if not ok(q): continue
            reasons=[c[j] for j in loc if q[j] in (2,3)]
            if not reasons: continue
            new+=1
            for j in loc: add([-new,var(c[j],q[j])])
            for i in reasons: why[i].append(new)
    for i in range(30):
        if i not in U: add([var(i,1)]+why[i])
    if sym:
        for a in AUT:
            if {a[i] for i in U}!=U: continue
            pref=[]
            for i,j in enumerate(a):
                if i==j or i in U: continue
                for x,y in ((2,1),(3,1),(3,2)): add(pref+[-var(i,x),-var(j,y)])
                new+=1
                for x in (1,2,3): add(pref+[-var(i,x),-var(j,x),new])
                pref=[-new]
    return s
def getprof(model,U):
    pos=set(x for x in model if x>0)
    return tuple(4 if i in U else next(x for x in (1,2,3) if var(i,x) in pos) for i in range(30))
def forbid(s,p): s.add_clause([-var(i,x) for i,x in enumerate(p) if x!=4])
def move(p):
    mid=[i for i,x in enumerate(p) if x in (2,3)]
    sig=[0]*30
    for j,c in enumerate(C):
        if tuple(p[i] for i in c) in TIGHT[len(c)]:
            for i in c: sig[i]|=1<<j
    assert all(sig[i] for i in mid)
    for i,j in it.combinations(mid,2):
        if sig[i]!=sig[j]: continue
        for sign in (-1,1):
            q=list(p); q[i]+=1; q[j]+=sign
            if not eligible(q): continue
            q[i]-=2; q[j]-=2*sign
            if eligible(q): return i,j,sign
M=[m for m in range(128) if m.bit_count()==3]
ALL=(1<<35)-1
R={x:[sum(1<<j for j,b in enumerate(M) if x-1<=3-(a&b).bit_count()<=x)
      for a in M] for x in range(1,5)}
def coloring(p):
    adj=[[] for _ in range(12)]
    for (u,v),x in zip(E,p):
        adj[u].append((v,R[x])); adj[v].append((u,R[x]))
    def search(dom,todo):
        if not todo: return tuple(M[x.bit_length()-1] for x in dom)
        u=min(todo,key=lambda v:dom[v].bit_count())
        rest=todo-{u}; cand=dom[u]
        while cand:
            b=cand&-cand; cand-=b; j=b.bit_length()-1
            d=dom.copy(); d[u]=b
            for v,rows in adj[u]:
                d[v]&=rows[j]
                if not d[v]: break
            else:
                sol=search(d,rest)
                if sol is not None: return sol
    dom=[ALL]*12; dom[0]=1
    return search(dom,set(range(12)))
'''
    exec(compile(src, str(path), "exec"), h.__dict__)
    path.write_text(src)

def block_color_cube(s, U, p, masks):
    # Seven integer mask masses are an exact feasible terminal-LP point.
    assert len(masks)==12 and all(0<=m<128 and m.bit_count()==3 for m in masks)
    ds = tuple(3-(masks[u]&masks[v]).bit_count() for u,v in h.E)
    assert all(x-1<=d<=x for x,d in zip(p,ds))
    clause = [h.var(i,x) for i,d in enumerate(ds) if i not in U
              for x in (1,2,3) if not x-1<=d<=x]
    s.add_clause(clause)

t0=time.monotonic()
print("|Aut|",len(h.AUT),"induced cycles",sorted(Counter(map(len,h.C)).items()),flush=True)
rng=random.Random(274490)
us=[()]
for _ in range(3): us=h.strata(us)
skeletons={3:[u for u in us if h.bip(u)]}
print("3-unit skeletons: all",len(us),"bipartite",len(skeletons[3]),flush=True)
for n in range(4,9):
    chosen=set()
    while len(chosen)<24:
        u=tuple(sorted(rng.sample(range(30),n)))
        if h.bip(u): chosen.add(h.canonU(u))
    skeletons[n]=sorted(chosen)

failures=[]; examples={}
for n,group in skeletons.items():
    count=Counter()
    for U in group:
        if time.monotonic()-t0>235: break
        count["skeletons"]+=1
        with h.profile_solver(U) as s:
            for j in range(32):
                if not s.solve():
                    count["fully_discharged"]+=1
                    break
                p=h.getprof(s.get_model(),U)
                assert h.eligible(p)
                count["tight_models_examined"]+=1
                mv=h.move(p)
                if mv is not None:
                    count["two_edge_midpoints"]+=1
                    h.forbid(s,p)
                    continue
                masks=h.coloring(p)
                if masks is None:
                    failures.append((U,''.join(map(str,p))))
                    h.forbid(s,p)
                    count["needs_fractional_LP"]+=1
                else:
                    block_color_cube(s,U,p,masks)
                    count["exact_feasible_cubes"]+=1
                    if n not in examples:
                        examples[n]=(U,''.join(map(str,p)),masks)
    print("units",n,dict(count),"elapsed",round(time.monotonic()-t0,1),flush=True)
    if failures or time.monotonic()-t0>235: break
print("unscaled failures (not counterexamples)",failures[:20])
print("rebuildable feasible representatives",examples)
```
