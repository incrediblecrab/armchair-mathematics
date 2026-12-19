```python
from collections import Counter
from itertools import combinations
import networkx as nx

def label_budget(k):
    g = k + 1
    # In a mixed sole-crossing rectangle I x J, write A,B for its
    # nonempty low-row and low-column subsets. Expansion of A and B
    # gives |N_LL(A)|+|N_LL(B)| >= k+1. Their contributing LL edges
    # are disjoint, so every one of the g LL edges is covered.
    #
    # Anchor one isolated LL edge (a,b). If a is in I, charge the
    # witness to its high head, which cannot neighbor a. Otherwise
    # b is in J: charge its high tail, which cannot neighbor b.
    # No head is charged twice, nor any tail twice, by disjointness
    # of the shores at a common endpoint. Compute the exact budgets.
    edges = {(i,i) for i in range(k)}
    shapes = set()
    for i in range(g):
        for j in range(g):
            if (i,j) in edges:
                continue
            LL = edges | {(i,j)}
            isolated = sum(sum(x==a for x,y in LL)==1 and
                           sum(y==b for x,y in LL)==1 for a,b in LL)
            shapes.add((len({x for x,y in LL}),len({y for x,y in LL}),isolated))
    print("k",k,"LL shapes (active rows,active cols,isolated edges)", sorted(shapes))
    assert min(s[2] for s in shapes)>0
    budget = 2*(2*g-k)
    print("mixed-witness upper bound",budget,"of",3*g,
          "; distinct edges requiring pure witnesses >=",3*g-budget)
    # A perfect HH matching gives |N_HH(I)| >= |I| on a pure high
    # shore I. If its minimum HH degree d is 0 or 1, adding at least
    # k+2-d low neighbors already violates tightness. If d>=2, the
    # forest on I and its HH neighbors improves Hall to v >= (d-1)u+1.
    feasible = []
    for u in range(1,2*g+1):
        for d in range(1,k+2):
            for v in range(max(u,(d-1)*u+1,d),2*g+1):
                if v+k+2-d <= u+k:
                    feasible.append((u,d,v))
    print("pure shore (size,min HH degree,HH neighbors) with perfect HH matching:",feasible)
    assert not feasible and budget<3*g

def census():
    # Unrestricted k=4 HH topologies, not imposing the path pattern.
    # A critical HH graph is a forest: 20 vertices - 15 edges = 5 trees.
    # An unequal perfect matching requires each high copy to retain
    # at least one non-HH entry, hence HH degree <=5.
    k=4
    def rooted_sig(t,r,p):
        return tuple(sorted(rooted_sig(t,v,r) for v in t[r] if v!=p))
    trees={}
    for s in range(1,17):
        classes=Counter()
        for G in ([nx.empty_graph(1)] if s==1 else nx.nonisomorphic_trees(s)):
            if max(dict(G.degree()).values())>5:
                continue
            dist=nx.single_source_shortest_path_length(G,0)
            a=sum(d%2==0 for d in dist.values()); b=s-a
            # Maximum matching on a tree by matching a leaf and dropping
            # both endpoints. Rooted DP avoids modifying the graph.
            def visit(i,p):
                child=[visit(j,i) for j in G[i] if j!=p]
                base=sum(opt for opt,free in child)
                return (base+int(any(opt==free for opt,free in child)),base)
            m=visit(0,-1)[0]
            sizes=[(a,b),(b,a)]
            if a==b:
                centers=nx.center(G)
                if len(centers)==2:
                    u,v=centers
                    if rooted_sig(G,u,v)==rooted_sig(G,v,u):
                        sizes.pop()
            for a,b in sizes:
                if max(a,b)<=10:
                    classes[a,b,m]+=1
        trees[s]=classes
    # Multisets of oriented isomorphism types, grouped by the three
    # additive statistics. Count both orientations unless isomorphic.
    from math import comb
    dp=Counter({(0,0,0,0):1})
    for s,cls in trees.items():
        for (a,b,m),num in cls.items():
            nd=dp.copy()
            for (p,r,c,h),val in dp.items():
                for j in range(1,6-p):
                    rr=r+a*j; cc=c+b*j
                    if rr>10 or cc>10: break
                    nd[p+j,rr,cc,h+m*j]+=val*comb(num+j-1,j)
            dp=nd
    hist={m:dp[5,10,10,m] for m in range(11) if dp[5,10,10,m]}
    print("k=4 distinct row/column-preserving HH forest types by matching number:",hist)
    print("perfect-HH types excluded",hist[10],"of",sum(hist.values()))

label_budget(4)
census()
label_budget(5)
```
