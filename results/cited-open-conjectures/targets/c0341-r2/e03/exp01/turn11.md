```python
import itertools as it
import time, threading
from collections import Counter
from functools import cache
import networkx as nx
from pysat.solvers import Solver
from pysat.formula import WCNF
from pysat.examples.rc2 import RC2

# Two blocks, arbitrary injective identifications: no bound on interface
# size, number of arcs, or number of faces touched. In any planar quotient,
# each component off the other block lies in one face of that block.
start = time.monotonic()
def edge(u,v):
    return min(u,v),max(u,v)

def cycles(g):
    def dfs(p):
        for v in g[p[-1]]:
            if v==p[0] and len(p)>=3 and p[1]<p[-1]:
                yield p
            if v>p[0] and v not in p:
                yield from dfs(p+(v,))
    return [f for u in g for f in dfs((u,))]

def facial_possible(g,f):
    idx={v:i for i,v in enumerate(f)}
    rim={edge(u,f[i-1]) for i,u in enumerate(f)}
    att=[{idx[u],idx[v]} for u,v in g.edges if u in idx and v in idx and edge(u,v) not in rim]
    for c in nx.connected_components(g.subgraph(set(g)-set(f))):
        att.append({idx[v] for u in c for v in g[u] if v in idx})
    for a,b in it.combinations(att,2):
        if len(a&b)>=3:
            return False
        for u,v in it.combinations(sorted(a),2):
            if any(u<w<v for w in b) and any(w<u or v<w for w in b):
                return False
    return True

def maxima(g):
    adj=[sum(1<<j for j in g[i]) for i in range(len(g))]
    @cache
    def a(s):
        if not s:
            return 0
        b=s&-s
        r=s^b
        return max(a(r),1+a(r&~adj[b.bit_length()-1]))
    def gen(s,m):
        if not s:
            yield m
            return
        b=s&-s
        r=s^b
        q=r&~adj[b.bit_length()-1]
        if a(s)==a(r):
            yield from gen(r,m)
        if a(s)==1+a(q):
            yield from gen(q,m|b)
    s=(1<<len(g))-1
    ans=a(s),tuple(gen(s,0))
    a.cache_clear()
    return ans

def walks(g):
    ds=[[0]*len(g) for v in g]
    for u in g:
        s={u}
        for ell in range(6):
            for v in s:
                ds[u][v]|=1<<ell
            s={v for x in s for v in g[x]}
    return ds

blocks=[]
g=nx.cycle_graph(5)
known=((0,13),(2,16),(3,4),(5,6),(8,9))
for t,a in enumerate((0,2,5,8),1):
    x,y=g[a]
    n=len(g)
    g.remove_node(a)
    nx.add_path(g,(a,n,n+1,n+2))
    g.add_edges_from(it.product((x,y),(a,n+2)))
    cs=cycles(g)
    fs=[f for f in cs if facial_possible(g,f)]
    assert set(fs)=={f for f in cs if len(f)==5}
    pent=[{edge(v,f[i-1]) for i,v in enumerate(f)} for f in fs]
    H=set()
    def hit(s):
        c=next((c for c in pent if c.isdisjoint(s)),None)
        if c is None:
            assert len(s)==t+1
            H.add(tuple(sorted(s)))
        elif len(s)<=t:
            for e in c:
                hit(s|{e})
    hit(set())
    for F in sorted(H,key=lambda f:(f!=known,f)):
        h=g.copy()
        added={}
        for u,v in F:
            n=len(h)
            h.remove_edge(u,v)
            nx.add_path(h,(u,n,n+1,v))
            added[u,v],added[v,u]=(n,n+1),(n+1,n)
        if any(b["t"]==t and nx.is_isomorphic(h,b["g"]) for b in blocks):
            continue
        faces=[tuple(w for i,u in enumerate(f) for w in (u,)+added.get((u,f[(i+1)%5]),()))
               for f in fs]
        assert all(len(f)==7 for f in faces)
        a0,ms=maxima(h)
        assert 2*len(h)-5*a0==-1
        blocks.append(dict(t=t,F=F,g=h,fs=faces,ms=ms,a=a0,ds=walks(h)))
print("block classes; explicit 27-vertex example index:",
      dict(Counter(b["t"] for b in blocks)),next(i for i,b in enumerate(blocks) if b["F"]==known),
      flush=True)

def incompatible(x,y):
    return any((i+j)%2 and i+j<7 for i in range(6) if x>>i&1
               for j in range(6) if y>>j&1)
bad=[[incompatible(x,y) for y in range(64)] for x in range(64)]

def experiment(b1,b2,seconds):
    A,B=(b["g"] for b in (b1,b2))
    n,m=len(A),len(B)
    ids=it.count(1)
    X=[[next(ids) for _ in range(m)] for _ in range(n)]
    Xt=list(zip(*X))
    clauses=[]
    def side(g,h,X,b):
        # Matched vertex or one containing face from the complete list of
        # possible faces over all embeddings. Different choices are allowed
        # to use mutually inconsistent embeddings: only a necessary filter.
        face=[[next(ids) for _ in b["fs"]] for u in range(len(g))]
        for u in g:
            vals=list(X[u])+face[u]
            clauses.append(vals)
            # Sequential at-most-one, parsimonious semantics for vals.
            s=[]
            for j,x in enumerate(vals):
                if j:
                    clauses.append([-s[-1],-x])
                if j+1<len(vals):
                    z=next(ids)
                    clauses.append([-x,z])
                    if s:
                        clauses.append([-s[-1],z])
                    s.append(z)
            for fi,f in enumerate(b["fs"]):
                for v in g[u]:
                    clauses.append([-face[u][fi],face[v][fi]]+[X[v][w] for w in f])
        return face
    fa=side(A,B,X,b2)
    fb=side(B,A,Xt,b1)
    # A new edge joining old vertices would be a chord in some facial C7,
    # hence create a triangle or pentagon. The matching must be induced.
    for i,j in it.combinations(range(n),2):
        x=b1["ds"][i][j]
        e=A.has_edge(i,j)
        for u,v in it.combinations(range(m),2):
            if e!=B.has_edge(u,v) or bad[x][b2["ds"][u][v]]:
                clauses.extend(([-X[i][u],-X[j][v]],[-X[i][v],-X[j][u]]))
    # Fix the first mapped source vertex's target up to target automorphism.
    aut=nx.algorithms.isomorphism.GraphMatcher(B,B).isomorphisms_iter()
    orbit=[{u} for u in range(m)]
    for p in aut:
        for u,v in p.items():
            orbit[u].add(v)
    mapped=[]
    for i in range(n):
        z=next(ids)
        clauses.append([-z]+X[i])
        clauses.extend([[-x,z] for x in X[i]])
        for u in range(m):
            if min(orbit[u])!=u:
                clauses.append(mapped+[-X[i][u]])
        mapped.append(z)
    clauses.append(mapped)

    # For each source maximum, every target maximum must disagree on at
    # least one identified vertex. The two flags per target vertex are
    # shared across all target maxima to keep clause lengths small.
    for s in b1["ms"]:
        pos,neg=[],[]
        for u in range(m):
            a,c=next(ids),next(ids)
            pos.append(a)
            neg.append(c)
            clauses.append([-a]+[X[i][u] for i in range(n) if s>>i&1])
            clauses.append([-c]+[X[i][u] for i in range(n) if not s>>i&1])
            clauses.append([-a,-c])
        for r in b2["ms"]:
            clauses.append([neg[u] if r>>u&1 else pos[u] for u in range(m)])
    count=Counter()
    deadline=time.monotonic()+seconds
    with Solver(name="g4",bootstrap_with=clauses) as sol:
        del clauses
        while True:
            left=deadline-time.monotonic()
            if left<=0:
                return "unfinished",dict(count)
            timer=threading.Timer(left,sol.interrupt)
            timer.start()
            try:
                ans=sol.solve_limited(expect_interrupt=True)
            finally:
                timer.cancel()
                timer.join()
            if ans is None:
                return "unfinished",dict(count)
            if not ans:
                return "all admissible injections compatible",dict(count)
            model={v for v in sol.get_model() if v>0}
            matched={u:i for i in A for u in B if X[i][u] in model}
            assert len(set(matched.values()))==len(matched)
            assert all(any(((s>>i)^(r>>u))&1 for u,i in matched.items())
                       for s in b1["ms"] for r in b2["ms"])
            q=A.copy()
            mp=dict(matched)
            w=[1]*n
            for u in B:
                if u in mp:
                    w[mp[u]]+=1
                else:
                    mp[u]=len(w)
                    w.append(1)
            q.add_edges_from((mp[u],mp[v]) for u,v in B.edges)
            assert not nx.number_of_selfloops(q)
            ds=walks(q)
            short=any(ds[v][v]&42 for v in q)
            if short:
                # A short odd walk persists under additional identifications.
                sol.add_clause([-X[i][u] for u,i in matched.items()])
                count["short odd"]+=1
                continue
            if not nx.check_planarity(q)[0]:
                # Further identifications can restore planarity; exclude only
                # this exact matching, not its supersets.
                sol.add_clause([-x if x in model else x for row in X for x in row])
                count["nonplanar"]+=1
                continue
            formula=WCNF()
            for u,v in q.edges:
                formula.append([-u-1,-v-1])
            for i,z in enumerate(w):
                formula.append([i+1],weight=z)
            with RC2(formula) as solver:
                solver.compute()
                W=sum(w)
                M=W-solver.cost
            assert M<b1["a"]+b2["a"] and 2*W>5*M
            # Odd girth is exactly seven: each block embeds injectively.
            print("CERTIFICATE: two (t,F), second->first injection, quotient edges, "
                  "weights, simple, planar, odd girth, W,M,2W-5M:",
                  (b1["t"],b1["F"]),(b2["t"],b2["F"]),sorted(matched.items()),
                  sorted(q.edges),w,True,True,7,W,M,2*W-5*M,flush=True)
            raise SystemExit

big=next(i for i,b in enumerate(blocks) if b["F"]==known)
cases=[(0,0),(0,1),(1,1),(0,big),(1,big)]
cases+= [(i,j) for i in (0,1) for j in range(2,len(blocks)) if j!=big]
results=Counter()
for i,j in cases:
    remaining=244-(time.monotonic()-start)
    if remaining<3:
        break
    before=time.monotonic()
    ans,c=experiment(blocks[i],blocks[j],min(remaining,12))
    results[ans]+=1
    print("class pair, result, rejected complete quotients, seconds:",
          (i,j),ans,c,round(time.monotonic()-before,1),flush=True)
print("completed vs unfinished:",dict(results),flush=True)
```
