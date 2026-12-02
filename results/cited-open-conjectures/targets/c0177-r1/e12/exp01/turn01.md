```python
import os, sys, shutil, tempfile, time
from pathlib import Path
w = Path(tempfile.mkdtemp(prefix="packing-kernel-"))
print("Workspace:", w, flush=True)
print("Local tools:", {s: shutil.which(s) for s in
      ("geng", "nauty-geng", "genreg", "labelg", "nauty-labelg", "g++", "drat-trim")}, flush=True)
(w / "search.py").write_text(r'''
import itertools, time
import networkx as nx
from pysat.solvers import Solver

R = (1,1,2,3)

def prepare(G):
    n = len(G)
    assert set(G) == set(range(n)) and nx.is_connected(G)
    assert not list(nx.bridges(G)) and all(d == 3 for _,d in G.degree())
    E = sorted(tuple(sorted(e)) for e in G.edges())
    m = len(E)
    adj = [[] for _ in range(n+m)]
    # One-based signed selector: +i means subdivided, -i means direct.
    for i,(u,v) in enumerate(E,1):
        x = n+i-1
        for a,b,g in ((u,v,-i),(u,x,i),(v,x,i)):
            adj[a].append((b,g)); adj[b].append((a,g))
    # key = two vertex-colour assignments; value = their conflict guards.
    rules = {}
    def put(a,c,b,d,g):
        if a>b: a,b,c,d=b,a,d,c
        rules.setdefault((a,c,b,d),set()).add(frozenset(g))
    for start in range(n+m):
        def walk(v, path, guards):
            k = len(path)-1
            if v>start:
                for c,r in enumerate(R):
                    if k<=r: put(start,c,v,c,guards)
            if k==3: return
            for z,g in adj[v]:
                if z not in path and -g not in guards:
                    walk(z,path+(z,),guards|{g})
        walk(start,(start,),frozenset())
    for i,(u,v) in enumerate(E,1):
        for a,b in itertools.permutations((u,v,n+i-1),2):
            put(a,2,b,3,(i,))
    # Merge complementary cubes, then absorb supersets; both preserve the DNF.
    out = []
    for key,terms in rules.items():
        while True:
            new = {t-{g} for t in terms for g in t if (t-{g})|{-g} in terms}
            new -= terms
            if not new: break
            terms |= new
        for t in terms:
            if not any(z<t for z in terms):
                out.append((*key,tuple(sorted(t))))
    return n,E,out

def actual(n,E,bits):
    G = nx.Graph()
    G.add_nodes_from(range(n))
    for j,(u,v) in enumerate(E):
        if bits[j]:
            G.add_edges_from(((u,n+j),(v,n+j)))
        else:
            G.add_edge(u,v)
    return G

def check(n,E,bits,col):
    G = actual(n,E,bits)
    for u in G:
        for v,d in nx.single_source_shortest_path_length(G,u,cutoff=R[col[u]]).items():
            assert v==u or col[v]!=col[u]
    for j,(u,v) in enumerate(E):
        if bits[j]:
            assert not {2,3} <= {col[u],col[v],col[n+j]}

def run(G, seconds=100, check_every=1):
    n,E,rules = prepare(G)
    m = len(E)
    def x(v,c): return m+1+4*v+c
    start = time.monotonic()
    with Solver(name='g4') as lab, Solver(name='g4') as choices:
        for v in range(n+m):
            q=[x(v,c) for c in range(4)]
            lab.add_clause(q)
            for a,b in itertools.combinations(q,2): lab.add_clause([-a,-b])
        for a,c,b,d,t in rules:
            lab.add_clause([-g for g in t]+[-x(a,c),-x(b,d)])
        # Explicitly introduce all master variables.
        for g in range(1,m+1): choices.add_clause([g,-g])
        nextvar=m
        indicators={}
        count=0
        while choices.solve():
            bits=[v>0 for v in choices.get_model()[:m]]
            ass=[i if b else -i for i,b in enumerate(bits,1)]
            if not lab.solve(assumptions=ass):
                return ("CANDIDATE",count,[e for j,e in enumerate(E) if bits[j]])
            model=lab.get_model()
            col=[next(c for c in range(4) if model[x(v,c)-1]>0) for v in range(n+m)]
            # Choose useful dormant labels; these do not alter the current witness.
            for j,(u,v) in enumerate(E):
                if not bits[j]:
                    lo={col[u],col[v]} & {0,1}
                    if len(lo)<2: col[n+j]=min({0,1}-lo)
                    else: col[n+j]=2
            if count % check_every == 0: check(n,E,bits,col)
            bad={t for a,c,b,d,t in rules if col[a]==c and col[b]==d}
            assert () not in bad and not any(all(ass[abs(g)-1]==g for g in t) for t in bad)
            units={t[0] for t in bad if len(t)==1}
            disj=list(units)
            for t in bad:
                if len(t)<2 or any(g in units for g in t): continue
                if t not in indicators:
                    nextvar+=1
                    indicators[t]=nextvar
                    for g in t: choices.add_clause([-nextvar,g])
                disj.append(indicators[t])
            choices.add_clause(disj)
            count+=1
            if time.monotonic()-start>seconds: return ("partial",count)
        return ("covered",count,2**m)
''')
sys.path.insert(0,str(w))
import networkx as nx
from search import run
def gp(k):
    G=nx.Graph()
    for i in range(7):
        G.add_edges_from(((i,(i+1)%7),(i,7+i),(7+i,7+(i+k)%7)))
    return G
for name,G in [("Heawood",nx.heawood_graph())]+[(f"GP(7,{k})",gp(k)) for k in (1,2,3)]:
    t=time.monotonic()
    ans=run(G,seconds=36,check_every=16)
    print(name, nx.to_graph6_bytes(G,header=False).strip().decode(), ans,
          "seconds",round(time.monotonic()-t,2),flush=True)
    if ans[0]=="CANDIDATE": break
```
