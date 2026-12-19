```python
from itertools import combinations, product
from time import monotonic
from pysat.solvers import Minisat22

# First DROP planarity completely. This can rule out every collar at once.
# Mark each terminal pair by its walks of lengths 1, 2, 3. Length 1
# implies length 3, and lengths 2 and 3 together give a forbidden odd
# closed walk of length 5. Conversely these tests after closure catch
# every expanded 3- or 5-cycle, including ones through multiple hubs.
P = [sum(1<<j for j in c) for c in combinations(range(5),2)]
laws = [(5,41,42,82,84),(9,37,42,82,84)]

def search(h,law,seconds):
    start=monotonic()
    n=7+h
    hubs=list(range(7,n))
    pairs=list(combinations(range(n),2))
    V={}
    def new():
        return len(V)+1
    for a,b in pairs:
        for l in (1,2,3): V[a,b,l]=new()
    def x(a,b,l):
        return V[min(a,b),max(a,b),l]
    fixed=[sum(1<<j for j,m in enumerate(law) if m>>i&1) for i in range(7)]
    def conflict(a,b):
        return 3 if a==b else 1 if a&b else 2
    vars0=len(V)
    with Minisat22() as s:
        for a,b in pairs:
            s.add_clause([-x(a,b,1),x(a,b,3)])
            s.add_clause([-x(a,b,2),-x(a,b,3)])
            if b<7:
                d=(b-a)%7
                for l in (1,2,3):
                    reachable=any((2*j-l)%7==d for j in range(l+1))
                    # An extra rim-to-rim short path of a parity not realized
                    # on the rim makes an odd walk of length at most five.
                    s.add_clause([x(a,b,l) if reachable else -x(a,b,l)])
        for a,b in pairs:
            for c in range(n):
                if c in (a,b): continue
                for i,j in [(1,1),(1,2),(2,1)]:
                    s.add_clause([-x(a,c,i),-x(b,c,j),x(a,b,i+j)])

        # Canonically order the hubs by their 21-bit closed spoke vectors.
        for u,v in zip(hubs,hubs[1:]):
            equal=None
            for i,l in product(range(7),(1,2,3)):
                a,b=x(i,u,l),x(i,v,l)
                prefix=[] if equal is None else [-equal]
                s.add_clause(prefix+[-a,b])
                nxt=new(); V['prefix',u,i,l]=nxt
                s.add_clause(prefix+[a,b,nxt])
                s.add_clause(prefix+[-a,-b,nxt])
                equal=nxt

        for u,c in product(hubs,P):
            v=new(); V['bad',u,c]=v
            forbid=[x(i,u,conflict(fixed[i],c)) for i in range(7)]
            s.add_clause([-v]+forbid)
            for f in forbid: s.add_clause([-f,v])
        for ass in product(P,repeat=h):
            s.add_clause([V['bad',u,c] for u,c in zip(hubs,ass)]+
                         [x(7+i,7+j,conflict(ass[i],ass[j]))
                          for i,j in combinations(range(h),2)])
        while monotonic()<start+seconds:
            s.conf_budget(3000)
            ans=s.solve_limited()
            if ans is not None: break
        else: return "unfinished",s.accum_stats()['conflicts']
        if not ans: return "UNSAT: all extend, even without planarity",s.accum_stats()['conflicts']
        model=set(s.get_model())
        paths=[(a,b,min(l for l in (1,2,3) if x(a,b,l) in model))
               for a,b in pairs if b>=7 and any(x(a,b,l) in model for l in (1,2,3))]
        def extends(paths):
            for ass in product(P,repeat=h):
                col=fixed+list(ass)
                if all(not (col[a]&col[b]) if l==1 else
                       bool(col[a]&col[b]) if l==2 else col[a]!=col[b]
                       for a,b,l in paths): return True
            return False
        assert not extends(paths)
        for e in paths[:]:
            q=[f for f in paths if f!=e]
            if not extends(q): paths=q
        import networkx as nx
        G=nx.cycle_graph(7)
        for a,b,l in paths:
            nodes=[a]+[(a,b,i) for i in range(1,l)]+[b]
            nx.add_path(G,nodes)
        # Exact odd girth via the bipartite double cover.
        B=nx.Graph()
        for u,v in G.edges:
            for p in (0,1): B.add_edge((u,p),(v,1-p))
        og=min(nx.shortest_path_length(B,(i,0),(i,1)) for i in G)
        assert og==7
        G.add_edges_from([('exterior',i) for i in range(7)])
        return ("blocked integral law ONLY",paths,"odd girth",og,
                "rim cofacial",nx.check_planarity(G)[0])

for h,seconds in [(2,8),(3,16),(4,40),(5,65)]:
    for label,law in zip("AB",laws):
        t=monotonic()
        result=search(h,law,seconds)
        print(h,label,result,"seconds",round(monotonic()-t,2),flush=True)
```
