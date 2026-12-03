```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from random import Random
from time import monotonic
from threading import Timer
import networkx as nx
from pysat.solvers import Minisat22
from pysat.card import ITotalizer

rng=Random(133813)
def edge(u,v): return tuple(sorted((u,v)))
H=nx.Graph()
H.add_nodes_from(range(38))
def X(i): return (9+i%9,i%9,18+i%9)
for i in range(9):
    t,a,d=X(i); T,A,D=X(i+1); r=27+i
    H.add_edges_from([(36,t),(37,d),(a,t),(a,d),(t,T),(d,D)])
    H.add_edges_from((r,x) for x in (t,a,d,T,A,D))
edges=sorted(edge(u,v) for u,v in H.edges())
ix={e:i for i,e in enumerate(edges)}
def eb(u,v): return 1<<ix[edge(u,v)]
def ids(m):
    while m:
        b=m&-m; yield b.bit_length()-1; m-=b
U=(1<<108)-1
V=(1<<38)-1
rep=[(36,9),(0,9),(0,27),(9,10),(9,27)]
anchors=[int(x,16) for x in [
    "629fd5c39735c32e72cf63d2cad","1f8330bbe1fdc3e3727c3cfe9c9",
    "b43a9672ba32730b07b9f85d536","b90e497cba95c72b2bb7ecbd8d3",
    "6d277dd968f7c723a7d3acb953a"]]
cy={3:[],5:[],7:[]}
def walk(v,u,seen,n,first,m):
    if n in cy and first<u and H.has_edge(u,v): cy[n].append(m|eb(u,v))
    if n<7:
        for w in H[u]:
            if w>v and not seen>>w&1:
                walk(v,w,seen|1<<w,n+1,w if n==1 else first,m|eb(u,w))
for v in H: walk(v,v,1<<v,1,-1,0)
assert [len(x) for x in cy.values()]==[72,252,2088]

perms=[]
for shift in range(9):
    for sign in (-1,1):
        for swap in range(2):
            def perm(v):
                if v>=36: return v^swap
                j,i=divmod(v,9)
                if swap and j in (1,2): j=3-j
                return 9*j+(shift+sign*i-(j==3 and sign<0))%9
            perms.append([ix[edge(perm(u),perm(v))] for u,v in edges])

# Enumerate independent 17-sets as 17-cliques in the complement.
# Greedy coloring bounds the clique size. A cap only limits cut generation,
# never the validity of returning "none".
def sets17(m,cap):
    adj=[V^(1<<i) for i in range(38)]
    for j in ids(m):
        u,v=edges[j]; adj[u]^=1<<v; adj[v]^=1<<u
    out=[]
    def visit(P,need,sel):
        if need==1:
            for v in ids(P):
                out.append(sel|1<<v)
                if len(out)==cap: break
            return
        order=[]; bounds=[]
        rest=P; c=0
        while rest:
            c+=1; q=rest
            while q:
                b=q&-q; v=b.bit_length()-1
                rest^=b; q=(q^b)&~adj[v]
                order.append(v); bounds.append(c)
        for k in range(len(order)-1,-1,-1):
            if bounds[k]<need: break
            v=order[k]; b=1<<v
            visit(P&adj[v],need-1,sel|b)
            if len(out)>=cap: return
            P^=b
    visit(V,17,0)
    return out

@lru_cache(maxsize=130000)
def inside(S):
    m=0
    for j,(u,v) in enumerate(edges):
        if S>>u&1 and S>>v&1: m|=1<<j
    return m

# Do not assume alpha-criticality, which need not survive a local radius
# restriction. Distance counts only deleted anchor edges; additions are free.
def run(orb,limit):
    B=anchors[orb]; marked=eb(*rep[orb]); stop=monotonic()+limit
    bad=cy[3]+cy[5]+[c for c in cy[7] if not c&marked]
    conflicts=[[] for _ in edges]
    for c in bad:
        for j in ids(c): conflicts[j].append(c^(1<<j))
    for L in conflicts: L.sort(key=int.bit_count)
    def complete(m):
        js=list(ids(U^m)); rng.shuffle(js)
        for j in js:
            if not any((c&m)==c for c in conflicts[j]): m|=1<<j
        return m
    s=Minisat22(bootstrap_with=[[-j-1 for j in ids(c)] for c in bad])
    s.add_clause([marked.bit_length()])
    tot=ITotalizer(lits=[-j-1 for j in ids(B)],ubound=22,top_id=108)
    s.append_formula(tot.cnf.clauses)
    cuts=set()
    def addcut(C,sym):
        J=list(ids(C))
        for p in (perms if sym else [range(108)]):
            D=sum(1<<p[j] for j in J)
            if D not in cuts:
                cuts.add(D); s.add_clause([j+1 for j in ids(D)])
    for a in anchors:
        cs=sorted({inside(S) for S in sets17(a,256)},key=int.bit_count)
        for i,c in enumerate(cs): addcut(c,i<32)
    count=0; sat_time=0.; highest=-1
    # Ask successively larger boxes, keeping all independently valid cuts.
    for d in range(23):
        while monotonic()<stop:
            s.set_phases([j+1 for j in range(108)])
            rem=stop-monotonic()
            if rem<=0: break
            timer=Timer(rem,s.interrupt); timer.daemon=True; timer.start()
            t=monotonic()
            try: ok=s.solve_limited(assumptions=[-tot.rhs[d]],expect_interrupt=True)
            finally: timer.cancel(); timer.join(); s.clear_interrupt()
            sat_time+=monotonic()-t
            if ok is None: break
            if not ok:
                highest=d
                print("orbit",orb,"UNSAT deletion radius",d,"masks tested",count,
                      "cuts",len(cuts),flush=True)
                break
            model=s.get_model()
            m=complete(sum(1<<(x-1) for x in model if 1<=x<=108))
            assert (B&~m).bit_count()<=d and m&marked
            S=sets17(m,192)
            count+=1
            if not S:
                F=H.copy(); F.remove_edges_from(edges[j] for j in ids(U^m))
                a=max(map(len,nx.find_cliques(nx.complement(F))))
                u,v=rep[orb]; G=F.copy(); G.remove_edge(u,v)
                G.add_edges_from([(u,38),(38,39),(39,v)])
                b=max(map(len,nx.find_cliques(nx.complement(G))))
                assert a<=16 and b==a+1 and nx.check_planarity(G)[0]
                assert all(c&m!=c for c in bad)
                print("COUNTEREXAMPLE",orb,rep[orb],hex(m),"alphaF,G",a,b,flush=True)
                return True
            cs=sorted({inside(z) for z in S},key=int.bit_count)
            assert all(not c&m for c in cs)
            for i,c in enumerate(cs[:48]): addcut(c,i<3 and len(cuts)<65000)
        if highest!=d: break
    print("summary",orb,"largest certified radius",highest,"models",count,
          "solver sec",round(sat_time,2),"cuts",len(cuts),flush=True)
    s.delete(); tot.delete()
    return False

for orb,seconds in [(1,62),(2,62),(4,62),(0,41),(3,41)]:
    if run(orb,seconds): break
```
