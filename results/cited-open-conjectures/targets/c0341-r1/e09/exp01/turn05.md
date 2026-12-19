```python
from collections import Counter
from itertools import combinations
from random import Random
from threading import Timer
from time import monotonic
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool

t0=monotonic()
rng=Random(830531)
def ids(x):
    while x:
        b=x&-x; yield b.bit_length()-1; x-=b
def ed(u,v): return (u,v) if u<v else (v,u)
def X(i): return (9+i%9,i%9,18+i%9)
H=nx.Graph()
H.add_nodes_from(range(38))
for i in range(9):
    t,a,d=X(i); T,A,D=X(i+1); r=27+i
    H.add_edges_from([(36,t),(37,d),(a,t),(a,d),(t,T),(d,D)])
    H.add_edges_from((r,z) for z in (t,a,d,T,A,D))
edges=sorted(ed(u,v) for u,v in H.edges())
ix={e:i for i,e in enumerate(edges)}
def E(u,v): return ix[ed(u,v)]+1
def mask(J): return sum(1<<j for j in J)
U=(1<<108)-1
V=(1<<38)-1
cy={3:[],5:[],7:[]}
def walk(v,u,seen,n,first,m):
    if n in cy and first<u and H.has_edge(u,v):
        cy[n].append(m|1<<(E(u,v)-1))
    if n<7:
        for w in H[u]:
            if w>v and not seen>>w&1:
                walk(v,w,seen|1<<w,n+1,w if n==1 else first,m|1<<(E(u,w)-1))
for v in H: walk(v,v,1<<v,1,-1,0)
assert [len(x) for x in cy.values()]==[72,252,2088]
group=[]
for a in range(9):
    for d in (-1,1):
        for sw in range(2):
            def perm(v):
                if v>=36: return v^sw
                k,i=divmod(v,9)
                if sw and k in (1,2): k=3-k
                return 9*k+(a+d*i-(k==3 and d<0))%9
            group.append([E(perm(u),perm(v))-1 for u,v in edges])
def images(c):
    js=list(ids(c))
    return {mask(p[j] for j in js) for p in group}
todo=set(cy[7]); cases=[]
while todo:
    c=min(todo); orbit=images(c); todo-=orbit
    cases.append((c,len(orbit)))

# Minimize F over all retained edge sets with alpha<=16, BEFORE choosing
# the final mark. All edges are then alpha-critical; the original mark
# still hits all sevens, or there are no sevens and any edge works.
s=Solver(name="cadical195")
pool=IDPool(start_from=109)
q=[pool.id() for _ in edges]
def add(x): s.add_clause(x)
s.append_formula(CardEnc.atmost(q,1,vpool=pool,encoding=EncType.seqcounter).clauses)
for j,b in enumerate(q): add([-b,j+1])
for k in (3,5,7):
    for c in cy[k]:
        js=list(ids(c))
        add([-j-1 for j in js]+([q[j] for j in js] if k==7 else []))

# On the repaired 40-vertex graph an odd-edge cover of size <=5 gives
# an independent set of at least ceil(35/2)=18. By planar integrality,
# its minimum odd-edge cover size is <= (|F|+2)/9.
s.append_formula(CardEnc.atleast(list(range(1,109)),52,vpool=pool,
                                encoding=EncType.totalizer).clauses)

# For a critical uv there is a 17-set in F-uv containing u,v. Its
# other 15 vertices are independent, avoid both selected neighborhoods,
# and dominate every selected neighbor x != u,v of either endpoint:
# otherwise replace the endpoint adjacent to x by x (triangle-free).
# Only retain witness variables in the radius needed for this test.
for j,(u,v) in enumerate(edges):
    shell=(set(H[u])|set(H[v]))-{u,v}
    cand=set().union(*(set(H[x]) for x in shell))-{u,v}
    z={y:pool.id() for y in sorted(cand)}
    for y,b in z.items():
        for w in (u,v):
            if H.has_edge(w,y): add([-b,-E(w,y)])
    for a,b in edges:
        if a in z and b in z: add([-z[a],-z[b],-E(a,b)])
    for x in shell:
        terms=[]
        for y in H[x]:
            if y not in z: continue
            b=pool.id(); add([-b,z[y]]); add([-b,E(x,y)])
            terms.append(b)
        for w in (u,v):
            if H.has_edge(w,x): add([-j-1,-E(w,x)]+terms)

# Additional tiny criticality cuts: replacing an endpoint in its witness
# requires a selected private neighbor, different from the other endpoint.
for z in H:
    for u in H[z]:
        for w in H[z]:
            if u==w: continue
            choices=[]
            for v in H[u]:
                if v in (z,w): continue
                a=E(u,v)
                if H.has_edge(w,v):
                    b=pool.id(); add([-b,a]); add([-b,-E(w,v)]); a=b
                choices.append(a)
            add([-E(u,z),-E(w,z)]+choices)

# Generate sound independent-set cuts. When planting a cycle we do not
# commit to which of its seven edges is to be repaired.
def sets17(m,cap):
    adj=[V^(1<<i) for i in range(38)]
    for j in ids(m):
        u,v=edges[j]; adj[u]^=1<<v; adj[v]^=1<<u
    out=[]
    def visit(P,need,S):
        if P.bit_count()<need: return
        if need==1:
            for v in ids(P):
                out.append(S|1<<v)
                if len(out)==cap: break
            return
        order=[]; bound=[]; r=P; h=0
        while r:
            h+=1; q0=r
            while q0:
                b=q0&-q0; v=b.bit_length()-1
                r^=b; q0=(q0^b)&~adj[v]
                order.append(v); bound.append(h)
        for i in range(len(order)-1,-1,-1):
            if bound[i]<need: return
            v=order[i]; b=1<<v
            visit(P&adj[v],need-1,S|b)
            if len(out)==cap: return
            P^=b
    visit(V,17,0)
    return out
def induced(S):
    return mask(j for j,(u,v) in enumerate(edges) if S>>u&1 and S>>v&1)
cuts=set()
def cut(c,sym):
    for d in images(c) if sym else (c,):
        if d not in cuts:
            cuts.add(d); add([j+1 for j in ids(d)])
anchors=[int(x,16) for x in [
    "629fd5c39735c32e72cf63d2cad","1f8330bbe1fdc3e3727c3cfe9c9",
    "b43a9672ba32730b07b9f85d536","b90e497cba95c72b2bb7ecbd8d3",
    "6d277dd968f7c723a7d3acb953a"]]
for a in anchors:
    cs=sorted({induced(S) for S in sets17(a,256)},key=int.bit_count)
    for c in cs[:48]: cut(c,True)
print("cycle orbits",len(cases),"sizes",dict(Counter(n for _,n in cases)),
      "vars",s.nof_vars(),"clauses",s.nof_clauses(),flush=True)

# Conflict budgets, rather than asynchronous interruption (CaDiCaL).
# Easier orbits can conclude while hard orbits keep all learned cuts.
cases.sort(key=lambda cn:(cn[0].bit_count(),cn[0]))
cases=[(0,0)]+cases
solved=set(); models=Counter(); found=False
for budget in (1200,4000,16000,60000,200000,900000):
    order=list(range(len(cases))); rng.shuffle(order)
    for i in order:
        if monotonic()-t0>=270 or found: break
        if i in solved: continue
        c,n=cases[i]
        A=[j+1 for j in ids(c)] if c else [-x for x in q]
        for it in range(12):
            if monotonic()-t0>=270: break
            s.conf_budget(budget)
            ok=s.solve_limited(assumptions=A)
            if ok is None: break
            if not ok:
                solved.add(i)
                print("excluded",i,hex(c),"labeled cycles",n,
                      "models",models[i],"t",round(monotonic()-t0,1),flush=True)
                break
            model=set(s.get_model())
            m=mask(j for j in range(108) if j+1 in model)
            S=sets17(m,128); models[i]+=1
            if not S:
                js=[j for j in range(108) if q[j] in model]
                j=js[0] if js else next(ids(m))
                F=nx.Graph(); F.add_nodes_from(H)
                F.add_edges_from(edges[h] for h in ids(m))
                u,v=edges[j]; G=F.copy(); G.remove_edge(u,v)
                G.add_edges_from([(u,38),(38,39),(39,v)])
                a=max(map(len,nx.find_cliques(nx.complement(F))))
                b=max(map(len,nx.find_cliques(nx.complement(G))))
                assert a<=16 and b==a+1 and nx.check_planarity(G)[0]
                assert all(x&m!=x for x in cy[3]+cy[5])
                assert all(x&m!=x or x>>j&1 for x in cy[7])
                print("COUNTEREXAMPLE",hex(m),edges[j],a,b,flush=True)
                found=True; break
            cs=sorted({induced(z) for z in S},key=int.bit_count)
            for k,d in enumerate(cs[:40]): cut(d,k<3 and len(cuts)<65000)
    print("budget",budget,"excluded",len(solved),"of",len(cases),"models",
          sum(models.values()),"cuts",len(cuts),"t",round(monotonic()-t0,1),flush=True)
    if found or len(solved)==len(cases) or monotonic()-t0>=270: break
print("no-seven case excluded:",0 in solved,"excluded labeled seven-cycles:",
      sum(cases[i][1] for i in solved),"of",len(cy[7]),flush=True)
```
