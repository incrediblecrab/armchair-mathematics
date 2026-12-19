```python
from collections import Counter
from itertools import combinations, permutations
from time import monotonic
from pysat.card import ITotalizer
from pysat.solvers import Cadical195
import networkx as nx

# Quantify the failure on one contact subfamily. The private matching is
# 0->5,1->6. Fix P=(2,5,6), Q={7,0,1}; optimize over every core and all
# six port permutations, not just over thinnings of a particular graph.
A,B,T=range(5),range(5,10),range(10,13)
P=(2,5,6)
Q=(7,0,1)
swap=(1,0,2,3,4,6,5,7,8,9)
orbits={}
for qs in permutations(Q):
    c=tuple(zip(P,qs))
    g=tuple(sorted((swap[p],swap[q]) for p,q in c))
    rep=min(c,g)
    orbits[rep]=orbits.get(rep,0)+1
assert sorted(orbits.values())==[1,1,2,2]

def build(c):
    C=[[1]]
    nv=1
    def var():
        nonlocal nv
        nv+=1
        return nv
    def add(ls):
        if 1 not in ls:
            C.append(sorted(set(l for l in ls if l!=-1)))
    def atmost(ls,k):
        k-=ls.count(1)
        ls=[l for l in ls if abs(l)>1]
        if k<0: C.append([])
        elif k<len(ls):
            C.extend([[-l for l in ss] for ss in combinations(ls,k+1)])
    def exact(ls,k):
        atmost(ls,k)
        atmost([-l for l in ls],len(ls)-k)

    d={(0,5):1,(1,6):1}
    for G in (A,B):
        for x in G:
            for y in G:
                if x!=y: d[x,y]=var()
    for b in B:
        for a in A:
            d[b,a]=var()
    for t,(p,q) in zip(T,c):
        d[p,t]=d[t,q]=1
    for t in T:
        for u in T:
            if t!=u: d[t,u]=1
    for i in range(10):
        exact([l for (x,y),l in d.items() if x==i],3+(i in B))
        exact([l for (x,y),l in d.items() if y==i],3+(i in A))
    core={(x,y):l for (x,y),l in d.items() if max(x,y)<10}
    for p,q in c: core[p,10]=core[10,q]=1
    for G,rev in ((A,False),(B,True)):
        for k in range(2,6):
            for U in combinations(G,k):
                others=set(range(11))-set(U)
                for S in combinations(sorted(others),2):
                    add([core[e] for i in U for j in others.difference(S)
                         if (e:=((j,i) if rev else (i,j))) in core])

    # The lexicographically least labeled graph in each orbit satisfies
    # these inequalities under permutations fixing the contact pairing.
    def lex(g):
        pref=1
        for e,l in sorted(d.items()):
            if l==1: continue
            r=d[g[e[0]],g[e[1]]]
            if l==r: continue
            add([-pref,-l,r])
            nxt=var()
            add([-pref,l,r,nxt]); add([-pref,-l,-r,nxt])
            pref=nxt
    for i,j in ((3,4),(8,9)):
        g=list(range(10)); g[i],g[j]=g[j],g[i]
        lex(g)
    if tuple(sorted((swap[p],swap[q]) for p,q in c))==c:
        lex(swap)

    waived=[]
    for b in B:
        for a in A:
            e=d[b,a]
            on,waive=var(),var()
            add([-on,e]); add([-waive,e])
            add([-e,on,waive]); add([-on,-waive])
            waived.append(waive)
            F,W,S=[0]*13,[0]*13,[]
            F[b],W[b],F[a],W[a]=on,-on,-1,1
            for i in range(13):
                if i in (b,a): continue
                f,w,s=var(),var(),var()
                F[i],W[i]=f,w
                S.append(s)
                add([f,w,s]); add([-f,-w]); add([-f,-s]); add([-w,-s])
                add([-f,on])
            atmost(S,2)
            for (u,v),l in d.items():
                if (u,v)!=(b,a): add([-F[u],-l,-W[v]])
    with ITotalizer(lits=waived,ubound=6,top_id=nv) as tot:
        C.extend(tot.cnf.clauses)
        rhs=list(tot.rhs)
    return Cadical195(bootstrap_with=C),rhs,core,d

def rows(n,E):
    R=[0]*n
    for u,v in E: R[u]|=1<<v
    return R
def transpose(n,E):
    return rows(n,[(v,u) for u,v in E])
def reach(R,start,live,goal=0):
    got=todo=start
    while todo and not got&goal:
        bit=todo&-todo
        todo-=bit
        new=R[bit.bit_length()-1]&live&~got
        todo|=new; got|=new
    return got
def masks(n):
    return [((1<<n)-1)^sum(1<<v for v in S)
            for k in range(3) for S in combinations(range(n),k)]
alive={n:masks(n) for n in (11,13,43)}
def badcuts(n,E):
    R,Z=rows(n,E),transpose(n,E)
    out=set()
    for live in alive[n]:
        x=live&-live
        F=reach(R,x,live)
        if F!=live: out.add((F,live^F))
        W=reach(Z,x,live)
        if W!=live: out.add((live^W,W))
    return out
def witnesses(n,E,targets):
    R=rows(n,E)
    out={}
    for u,v in targets:
        R[u]^=1<<v
        for live in alive[n]:
            if not (live>>u&live>>v&1): continue
            F=reach(R,1<<u,live,1<<v)
            if not F>>v&1:
                out[u,v]=(((1<<n)-1)^live,F)
                break
        R[u]^=1<<v
    return out

def query(state,k,budget):
    sol,rhs,core,d=state
    for _ in range(30):
        sol.conf_budget(budget)
        ok=sol.solve_limited(assumptions=[] if k==6 else [-rhs[k]])
        if ok is None: return "budget",None
        if not ok: return "UNSAT",None
        pos={v for v in sol.get_model() if v>0}
        bad=set()
        for n,arc in ((11,core),(13,d)):
            E={e for e,l in arc.items() if l in pos}
            for F,W in badcuts(n,E):
                bad.add(frozenset(l for (x,y),l in arc.items()
                                  if F>>x&1 and W>>y&1))
        if not bad:
            heavy=sorted((b,a) for b in B for a in A if (b,a) in E)
            assert len(heavy)==6
            cert=witnesses(13,E,heavy)
            gap=len(heavy)-len(cert)
            assert gap<=k
            return "SAT",(gap,E,heavy,cert)
        for cl in bad:
            assert 1 not in cl
            sol.add_clause(list(cl))
    return "budget",None

start=monotonic()
cases=sorted(orbits)
states=[build(c) for c in cases]
bounds=[[0,7] for c in cases]
best=[None]*len(cases)
for budget in (3000,12000,50000,150000,300000):
    for i,c in enumerate(cases):
        while monotonic()-start<225:
            lo,hi=bounds[i]
            if lo>=hi: break
            k=6 if hi==7 else (lo+hi-1)//2
            s,res=query(states[i],k,budget)
            if s=="budget": break
            if s=="UNSAT":
                bounds[i][0]=k+1
            else:
                bounds[i][1]=res[0]
                best[i]=res
            print("pairing",i,"waiver limit",k,s,"min removable bounds",bounds[i],flush=True)
    if all(lo==hi for lo,hi in bounds) or monotonic()-start>=225: break
for sol,*_ in states: sol.delete()
print("pairings, multiplicities and final bounds",
      [(c,orbits[c],bounds[i]) for i,c in enumerate(cases)],flush=True)

if any(r is not None for r in best):
    i=min((i for i,r in enumerate(best) if r is not None),key=lambda j:best[j][0])
    gap,E,heavy,cert=best[i]
    H=set()
    for j in range(4):
        def idx(x): return x-10 if x>=10 else 3+10*j+x
        for u,v in E:
            if min(u,v)>=10: continue
            x,y=idx(u),idx(v)
            H.add((x,y) if j<2 else (y,x))
    assert len(H)==152 and not badcuts(43,H)
    full=witnesses(43,H,H)
    removable=sorted(H-full.keys())
    assert len(removable)==4*gap
    u,v=removable[0]
    G=nx.DiGraph()
    G.add_nodes_from(range(43)); G.add_edges_from(sorted(H-{(u,v)}))
    paths=list(nx.node_disjoint_paths(G,u,v))[:3]
    assert len(paths)==3 and len(set.union(*(set(p[1:-1]) for p in paths)))==sum(len(p)-2 for p in paths)
    print("best pairing",cases[i],"13 closure row masks",rows(13,E))
    print("private heavy arcs",heavy,"critical mapping (arc -> separator mask,tail shore mask)",cert)
    print("43-vertex glue: deletion checks",len(alive[43]),"arcs",len(H),
          "critical",len(full),"removable",removable)
    print("degree (out,in) multiplicities",dict(Counter((G.out_degree(x)+(x==u),G.in_degree(x)+(x==v)) for x in G)))
    print("removable arc", (u,v),"three bypass paths",paths,flush=True)
```
