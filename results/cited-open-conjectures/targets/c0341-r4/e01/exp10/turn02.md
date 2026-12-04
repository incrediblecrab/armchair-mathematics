```python
from itertools import combinations
from collections import Counter, deque
from functools import lru_cache
import networkx as nx
from pysat.solvers import Solver

# Four-column quotient. m is the number of rows of octagonal cells before
# contraction. A domino contracts the unique bridge shared by its two cells.
p = 4

def full_pairings(m):
    @lru_cache(None)
    def rec(left):
        if not left:
            return [()]
        i = (left & -left).bit_length()-1
        x,y = i%p,i//p
        out = []
        for j in (p*y+(x+1)%p,p*y+(x-1)%p,i+p):
            if (left>>j)&1:
                out.extend(((i,j),)+s for s in rec(left^(1<<i)^(1<<j)))
        return out
    return rec((1<<(p*m))-1)

def canonical(t,m):
    def key(s,d,e):
        def f(i):
            return ((s*(i%p)+d)%p)+p*(m-1-i//p if e else i//p)
        return tuple(sorted(tuple(sorted((f(i),f(j)))) for i,j in t))
    return min(key(s,d,e) for s in (-1,1) for d in range(p) for e in (0,1))

def build(t,m):
    def v(x,y,k):
        return 4*(p*y+x%p)+k
    rep = {}
    def contract(a,b):
        assert a not in rep and b not in rep
        rep[a]=rep[b]=min(a,b)
    for i,j in t:
        x,y=i%p,i//p
        z,h=j%p,j//p
        if x==z:
            contract(v(x,max(y,h),0),v(x+1,max(y,h),2))
        else:
            assert y==h
            c=z if (x+1)%p==z else x
            contract(v(c,y,1),v(c,y+1,3))
    def q(x,y,k):
        a=v(x,y,k)
        return rep.get(a,a)
    G=nx.Graph()
    for x in range(p):
        for y in range(m+1):
            for k in range(4):
                G.add_edge(q(x,y,k),q(x,y,(k+1)%4))
            a,b=q(x,y,0),q(x+1,y,2)
            if a!=b: G.add_edge(a,b)
            if y<m:
                a,b=q(x,y,1),q(x,y+1,3)
                if a!=b: G.add_edge(a,b)
    i=t[0][0]
    x,y=i%p,i//p
    F=list(dict.fromkeys([q(x,y,0),q(x+1,y,2),q(x+1,y,1),q(x+1,y+1,3),
                          q(x+1,y+1,2),q(x,y+1,0),q(x,y+1,3),q(x,y,1)]))
    assert len(F)==7 and all(G.has_edge(F[k-1],z) for k,z in enumerate(F))
    assert not nx.number_of_selfloops(G) and nx.check_planarity(G)[0]
    # The exhibited heptagon is shortest iff no root has a same-level edge
    # at BFS level 1 or 2.
    for u in G:
        d=nx.single_source_shortest_path_length(G,u,cutoff=2)
        assert not any(d.get(b)==h for a,h in d.items() for b in G[a])
    return G,F

def color(G,F,a,b,budget):
    ids={v:i for i,v in enumerate(G)}
    def L(v,j): return a*ids[v]+j+1
    with Solver(name='g4') as S:
        for v in G:
            for J in combinations(range(a),a-b+1): S.add_clause([L(v,j) for j in J])
            for J in combinations(range(a),b+1): S.add_clause([-L(v,j) for j in J])
        for v,u in G.edges:
            for j in range(a): S.add_clause([-L(v,j),-L(u,j)])
        if (a,b)==(7,3):
            for i,v in enumerate(F):
                for h in range(3): S.add_clause([L(v,(i+2*h)%7)])
        else:
            for h in range(b):
                S.add_clause([L(F[0],h)])
                S.add_clause([L(F[1],b+h)])
        S.conf_budget(budget)
        res=S.solve_limited()
        if res:
            model=set(S.get_model())
            C={v:sum(1<<j for j in range(a) if L(v,j) in model) for v in G}
            assert all(x.bit_count()==b for x in C.values())
            assert all(not C[u]&C[v] for u,v in G.edges)
        return res

def test(m,group,ts):
    ts=sorted({canonical(t,m) for t in ts})
    counts=Counter()
    unresolved=[]
    for t in ts:
        G,F=build(t,m)
        tight=color(G,F,7,3,3000)
        if tight:
            counts["exact 7/3"]+=1
        else:
            target=color(G,F,5,2,8000)
            counts[f"7:3={tight},5:2={target}"]+=1
            if len(unresolved)<4: unresolved.append((t,tight,target))
    print("m",m,group,"inequivalent",len(ts),dict(counts),
          "non-tight-or-undecided examples",unresolved,flush=True)

for m in range(1,6):
    test(m,"complete paired-face blocks",full_pairings(m))

# Also test blocks in which the central adjacent cells alone are shortened
# in each row; flanking octagons are retained. The position of that central
# pair can shift between rows. Include aligned, alternating and winding cases.
for m in (2,3,4,5,6,8,11):
    pats=[]
    for f in (lambda y:1,lambda y:1+y%2,lambda y:1+2*(y%2),
              lambda y:1+y,lambda y:1+y//2,lambda y:1+abs(m//2-y)):
        pats.append(tuple((p*y+f(y)%p,p*y+(f(y)+1)%p) for y in range(m)))
    test(m,"central-pair blocks",pats)
```
