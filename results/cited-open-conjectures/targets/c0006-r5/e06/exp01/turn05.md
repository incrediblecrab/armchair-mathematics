```python
from itertools import combinations
from collections import Counter
import networkx as nx
from pysat.solvers import Solver
from time import monotonic

E = [(0,1),(0,2),(0,6),(1,3),(1,4),(2,3),(2,7),(3,5),(4,5),(4,7),(5,6),(6,7)]
H = nx.Graph(E)
cliques = list(nx.find_cliques(nx.complement(H)))

def search(weights):
    t0 = monotonic()
    W = tuple(map(int,weights))
    typ = [t for t,n in enumerate(W) for _ in range(n)]
    V = range(len(typ))
    Qs = [C for C in cliques if sum(W[t] for t in C)==13]
    s = Solver(name="cadical195")
    nv = 0
    def var():
        nonlocal nv
        nv += 1
        return nv
    def add(*c):
        s.add_clause(c)
    order = {(i,j):var() for i,j in combinations(V,2)}
    def lt(i,j):
        return order[i,j] if i<j else -order[j,i]
    for i,j,k in combinations(V,3):
        add(-lt(i,j),-lt(j,k),lt(i,k))
        add(lt(i,j),lt(j,k),-lt(i,k))
    for i in V:
        if i and typ[i-1]==typ[i]:
            add(lt(i-1,i))
    # Lexicographically order the first occurrences under weighted graph automorphisms.
    first = [typ.index(t) for t in range(8)]
    for p in nx.algorithms.isomorphism.GraphMatcher(H,H).isomorphisms_iter():
        if all(W[t]==W[p[t]] for t in range(8)):
            moved = next((t for t in range(8) if p[t]!=t),None)
            if moved is not None:
                add(lt(first[moved],first[p[moved]]))

    blue = [[i!=j and not H.has_edge(typ[i],typ[j]) for j in V] for i in V]
    for C in Qs:
        clique = [i for i in V if typ[i] in C]
        # a[i,k] means at least k clique vertices strictly precede i.
        a = {i:[None]+[var() for _ in range(12 if i in clique else 13)] for i in V}
        for row in a.values():
            for k in range(2,len(row)): add(-row[k],row[k-1])
        for q in clique:
            for i in V:
                if i==q: continue
                add(-lt(q,i),a[i][1])
                for k in range(1,13):
                    if k+1<len(a[i]): add(-lt(q,i),-a[q][k],a[i][k+1])
                    else: add(-lt(q,i),-a[q][k])
                if i not in clique:
                    for k in range(1,13): add(-lt(i,q),-a[i][k],a[q][k])
                    add(-lt(i,q),-a[i][13])
        for t in set(typ)-set(C):
            red = [q for q in clique if H.has_edge(t,typ[q])]
            if len(red)==13: continue
            for gap in range(14):
                r=gap+1
                ranks=[v-1-int(v>r) for v in (15-r,16-r) if 1<=v<=14 and v!=r]
                lo,hi=min(ranks),max(ranks)
                assert set(ranks)==set(range(lo,hi+1))
                witnesses=[]
                for q in red:
                    w=var(); witnesses.append(w)
                    if lo: add(-w,a[q][lo])
                    if hi<12: add(-w,-a[q][hi+1])
                for i in V:
                    if typ[i]==t:
                        add(*([-a[i][gap]] if gap else []),
                            *([a[i][gap+1]] if gap<13 else []),*witnesses)

    # Grow exactly the left-starting AP14 from its centre, not its reflection.
    # prev[i,j] is a left-starting even or right-starting odd path whose
    # extremes are i<j. At length 2 the order literal itself suffices.
    prev={(i,j):lt(i,j) for i in V for j in V if blue[i][j]}
    for length in range(3,15):
        nxt={}
        for i,j in prev:
            end = [] if length==14 else [var()]
            if end: nxt[i,j]=end[0]
            if length%2:
                for h in V:
                    if h!=j and blue[i][h]:
                        add(-prev[i,h],-lt(h,j),*end)
            else:
                for h in V:
                    if h!=i and blue[h][j]:
                        add(-prev[h,j],-lt(i,h),*end)
        prev=nxt
    s.conf_budget(18000)
    ans=s.solve_limited()
    print(weights,"tight cliques",Qs,"vars",nv,"answer",ans,
          "conflicts",s.accum_stats()["conflicts"],"sec",round(monotonic()-t0,2),flush=True)
    if ans:
        model=set(s.get_model())
        word=sorted(V,key=lambda i:sum(lt(j,i) in model for j in V if j!=i))
        w=[typ[i] for i in word]
        def counts(word):
            n=len(word)
            L={(i,j):1 for i,j in combinations(range(n),2) if not H.has_edge(word[i],word[j])}
            for k in range(3,15):
                L={(i,j):sum(L.get((i,h) if k%2 else (h,j),0) for h in range(i+1,j))
                   for i,j in L}
            return sum(L.values())
        tri=sum(not blue[i][j] and not blue[i][k] and not blue[j][k] for i,j,k in combinations(V,3))
        print("word","".join(map(str,w)),"red triangles",tri,"blue AP14",counts(w))
        if tri==counts(w)==0:
            print("red upper adjacency (1-based)", [[j+1 for j in range(i+1,len(w)) if H.has_edge(w[i],w[j])] for i in range(len(w))])
    s.delete()

for w in ("12665526","12664536","11663646","11662656"):
    search(w)
```
