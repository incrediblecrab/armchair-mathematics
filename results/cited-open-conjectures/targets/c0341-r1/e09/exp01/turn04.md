```python
from collections import Counter
from itertools import combinations
from random import Random
from threading import Timer
from time import monotonic
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start = monotonic()
rng = Random(427031)
def ids(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b
def edge(u,v): return (u,v) if u<v else (v,u)
def X(i): return (9+i%9,i%9,18+i%9)
H=nx.Graph()
H.add_nodes_from(range(38))
for i in range(9):
    t,a,d=X(i); T,A,D=X(i+1); r=27+i
    H.add_edges_from([(36,t),(37,d),(a,t),(a,d),(t,T),(d,D)])
    H.add_edges_from((r,x) for x in (t,a,d,T,A,D))
edges=sorted(edge(u,v) for u,v in H.edges())
ix={e:i for i,e in enumerate(edges)}
V=(1<<38)-1
assert len(edges)==108 and nx.check_planarity(H)[0]
cy={3:[],5:[],7:[]}
def walk(v,u,seen,n,first,m):
    if n in cy and first<u and H.has_edge(u,v):
        cy[n].append(m|1<<ix[edge(u,v)])
    if n<7:
        for w in H[u]:
            if w>v and not seen>>w&1:
                walk(v,w,seen|1<<w,n+1,w if n==1 else first,
                     m|1<<ix[edge(u,w)])
for v in H: walk(v,v,1<<v,1,-1,0)
assert [len(x) for x in cy.values()]==[72,252,2088]

def vp(shift,sign,swap):
    out=[]
    for v in H:
        if v>=36: out.append(v^swap); continue
        j,i=divmod(v,9)
        if swap and j in (1,2): j=3-j
        out.append(9*j+(shift+sign*i-int(j==3 and sign<0))%9)
    return out
def ep(v): return tuple(ix[edge(v[u],v[w])] for u,w in edges)
group=[ep(vp(i,d,s)) for i in range(9) for d in (-1,1) for s in (0,1)]
anchors=[int(x,16) for x in [
    "629fd5c39735c32e72cf63d2cad","1f8330bbe1fdc3e3727c3cfe9c9",
    "b43a9672ba32730b07b9f85d536","b90e497cba95c72b2bb7ecbd8d3",
    "6d277dd968f7c723a7d3acb953a"]]
def sets17(m,cap):
    adj=[V^(1<<i) for i in range(38)]
    for j in ids(m):
        u,v=edges[j]; adj[u]^=1<<v; adj[v]^=1<<u
    out=[]
    def visit(P,need,sel):
        if P.bit_count()<need: return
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
def induced(S):
    return sum(1<<j for j,(u,v) in enumerate(edges) if S>>u&1 and S>>v&1)
seedcuts=set()
for a in anchors:
    cs=sorted({induced(S) for S in sets17(a,256)},key=int.bit_count)
    for c in cs[:48]:
        J=list(ids(c))
        for p in group: seedcuts.add(sum(1<<p[j] for j in J))

def search(label,g,stop):
    parts=[]; rem=set(range(108))
    while rem:
        j=min(rem); O=[]
        while j in rem:
            O.append(j); rem.remove(j); j=g[j]
        parts.append(O)
    n=len(parts)
    var={j:i for i,O in enumerate(parts) for j in O}
    def project(J):
        c=0
        for j in ids(J): c|=1<<var[j]
        return c
    # Relabelings preserving the orbit partition preserve this subproblem.
    normal=[p for p in group if all(len({var[p[j]] for j in O})==1 for O in parts)]
    assert all(len({var[p[O[0]]] for O in parts})==n for p in normal)
    sym=list(set(tuple(var[p[O[0]]] for O in parts) for p in normal))
    rem=set(range(108)); marks=[]
    while rem:
        j=min(rem); marks.append(j); rem-={p[j] for p in normal}
    marklit={j:n+1+i for i,j in enumerate(marks)}
    s=Solver(name="g4")
    s.add_clause(list(marklit.values()))
    s.append_formula(CardEnc.atmost(list(marklit.values()),1,
                                    top_id=n+len(marks),encoding=EncType.seqcounter).clauses)
    for j,q in marklit.items(): s.add_clause([-q,var[j]+1])
    clauses=set()
    bad={project(c) for c in cy[3]+cy[5]}
    # To exempt a selected seven-cycle, the whole marked-edge orbit must
    # lie in it: each image of that cycle is simultaneously selected.
    whole={j:sum(1<<k for k in parts[var[j]]) for j in marks}
    for c in cy[7]:
        C=project(c)
        if any((C&b)==b for b in bad): continue
        choices=tuple(q for j,q in marklit.items() if c&whole[j]==whole[j])
        if not choices: bad.add(C)
        else: clauses.add((C,choices))
    bad=sorted(bad,key=int.bit_count)
    keep=[]
    for c in bad:
        if not any((c&b)==b for b in keep): keep.append(c)
    for c in keep: s.add_clause([-j-1 for j in ids(c)])
    cond=[]
    for c,qs in clauses:
        if not any((c&b)==b for b in keep):
            s.add_clause([-j-1 for j in ids(c)]+list(qs)); cond.append((c,qs))
    cuts=set()
    def cut(c):
        if c not in cuts:
            cuts.add(c); s.add_clause([j+1 for j in ids(c)])
    for c in seedcuts: cut(project(c))
    print(label,"edge variables",n,"mark representatives",len(marks),
          "cycle clauses",len(keep)+len(cond),"initial cuts",len(cuts),flush=True)
    tested=0; best=0
    # Added edges are chosen in entire orbits. This never introduces a
    # forbidden cycle; exhausting the 17-set cuts needs no maximality assumption.
    while monotonic()<stop:
        timer=Timer(max(.01,stop-monotonic()),s.interrupt)
        timer.daemon=True; timer.start()
        try:
            s.set_phases(list(range(1,n+1)))
            ok=s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel(); timer.join(); s.clear_interrupt()
        if ok is not True:
            print(label,"UNSAT" if ok is False else "UNKNOWN","models",tested,
                  "cuts",len(cuts),"elapsed",round(monotonic()-start,2),flush=True)
            s.delete(); return False
        model=set(s.get_model())
        j0,= [j for j,q in marklit.items() if q in model]
        q0=marklit[j0]
        M=sum(1<<j for j in range(n) if j+1 in model)
        avoid=keep+[c for c,qs in cond if q0 not in qs]
        order=[j for j in range(n) if not M>>j&1]; rng.shuffle(order)
        for j in order:
            m=M|1<<j
            if not any((m&c)==c for c in avoid): M=m
        mask=sum(1<<k for j in ids(M) for k in parts[j])
        assert mask>>j0&1
        S=sets17(mask,128)
        tested+=1
        if not S:
            F=nx.Graph(); F.add_nodes_from(H)
            F.add_edges_from(edges[j] for j in ids(mask))
            a=max(map(len,nx.find_cliques(nx.complement(F))))
            u,v=edges[j0]; G=F.copy(); G.remove_edge(u,v)
            G.add_edges_from([(u,38),(38,39),(39,v)])
            b=max(map(len,nx.find_cliques(nx.complement(G))))
            assert nx.check_planarity(G)[0] and b==a+1 and 3*40>7*b
            assert all(c&mask!=c for c in cy[3]+cy[5])
            assert all(c&mask!=c or c>>j0&1 for c in cy[7])
            print("COUNTEREXAMPLE",label,hex(mask),edges[j0],"alpha",a,b,flush=True)
            s.delete(); return True
        cs=sorted({project(induced(z)) for z in S},key=int.bit_count)
        assert all(not c&M for c in cs)
        for i,c in enumerate(cs[:40]):
            cut(c)
            if i<5 and len(cuts)<120000:
                J=list(ids(c))
                for p in sym: cut(sum(1<<p[j] for j in J))
    print(label,"UNKNOWN",tested,len(cuts),flush=True)
    s.delete(); return False

# Every nonidentity subgroup of D9 x C2 contains an element conjugate
# to one of these generators (take a prime-order element). Invariance
# is imposed on F only; the repaired edge may break all its symmetries.
cases=[("rotation3",(3,1,0)),("pole-swap",(0,1,1)),
       ("reflected-swap",(0,-1,1)),("reflection",(0,-1,0))]
for i,(label,args) in enumerate(cases):
    now=monotonic()
    stop=now+(start+278-now)/(len(cases)-i)
    if search(label,ep(vp(*args)),stop): break
```
