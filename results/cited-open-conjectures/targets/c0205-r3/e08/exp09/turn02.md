```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
import networkx as nx

# A = low outdegree / high indegree (7); B = the reverse (8).
# Delta is the excess on the high side. Two A's and one B have delta=2.
# For a tree component T, each vertex has nonnegative integer slack:
#   eps_x = 11 - delta_x - sum_incident_e (|far shore of e at x|-1).
# Indeed the far shores are disjoint and exclude x and its light neighbors.
# The two shore sizes minus one sum to 11, so sum_T(delta+eps)=11.
# At a leaf x, the near shore thus has size 1+delta_x+eps_x.
#
# Count heavy forests up to class- and delta-preserving isomorphism.
# First bound: a tight leaf has only own-class vertices in near shore U
# and separator S (the other vertices there are exactly its light neighbors).
# The delta_x other members of U therefore have heavy degree zero. For
# delta_x=1 these other members can have at most 3 outgoing arcs (or
# incoming in the reverse argument), contradicting their high degree.
# Delta_x=2 needs two isolates, impossible: after two isolates the last
# tree has weight >=18-4>11. Thus every leaf has eps>=1; |T|<=9.

def canonical(adj,color):
    def rooted(x,p):
        return (color[x],tuple(sorted(rooted(y,x) for y in adj[x] if y!=p)))
    return min(rooted(x,-1) for x in range(len(adj)))

species={}
for n in range(1,10):
    for g in ([nx.empty_graph(1)] if n==1 else nx.nonisomorphic_trees(n)):
        adj=tuple(tuple(g.neighbors(i)) for i in range(n))
        parity=nx.single_source_shortest_path_length(g,0)
        leaves=[i for i in range(n) if len(adj[i])==1]
        for flip in range(2):
            A=[i for i in range(n) if parity[i]%2==flip]
            B=[i for i in range(n) if i not in A]
            for a2,b2 in product(range(min(2,len(A))+1), range(min(1,len(B))+1)):
                if n+a2+b2+len(leaves)>11: continue
                for ii,jj in product(combinations(A,a2),combinations(B,b2)):
                    col=tuple((int(i in B),1+int(i in ii or i in jj)) for i in range(n))
                    key=canonical(adj,col)
                    if key not in species:
                        species[key]=(adj,col,(len(A),len(B),a2,b2))
bins={}
for spec in species.values():
    bins.setdefault(spec[2],[]).append(spec)

def pack(keys,c):
    if c==0:
        yield from product(*(bins[k] for k in keys))
        return
    used=tuple(map(sum,zip(*keys))) if keys else (0,0,0,0)
    for k in sorted(bins):
        if keys and k<keys[-1]: continue
        r=tuple(goal-u-v for goal,u,v in zip((7,8,2,1),used,k))
        if min(r)<0 or (c==1 and any(r)): continue
        if sum(r[:2])<c-1 or sum(r[:2])>9*(c-1): continue
        yield from pack(keys+[k],c-1)

# Strengthen the eps>=1 bound without choosing arcs inside A or B.
# With eps=1, U+S has at most one opposite-class vertex: every other
# slot is filled by x and its light neighbors. That opposite vertex
# cannot be in U, because it has a fixed bidirected own-class neighbor.
# Thus the delta_x+1 other U vertices are own-class, and all their
# heavy neighbors lie at the SAME opposite vertex in S, if any.
# Check the degree capacity there individually, including simple arcs.
def screen(trees):
    adj=[]; C=[]; ranges=[]
    for a,col,_ in trees:
        i=len(C); ranges.append(range(i,i+len(a))); C.extend(col)
        adj.extend(tuple(i+y for y in nb) for nb in a)
    D=list(map(len,adj))
    lower=[int(d==1) for d in D]
    for x,ns in enumerate(adj):
        if len(ns)!=1: continue
        side,delta=C[x]
        ok=False
        for w in [-1]+[i for i in range(15) if C[i][0]!=side and i!=ns[0]]:
            # U+S size = 4+delta. Donor v cannot send outside it (dually
            # receive from outside). Its available own-class slots exclude v.
            slots=3+delta-int(w!=-1)
            donors=sum(v!=x and C[v][0]==side and
                       (not adj[v] or adj[v]==(w,)) and
                       3+C[v][1]-D[v]<=slots for v in range(15))
            if donors>=delta+1: ok=True; break
        if not ok: lower[x]=2
    return all(sum(C[v][1]+lower[v] for v in R)<=11 for R in ranges)

ids={id(s):j for j,s in enumerate(species.values())}
for q,c in [(4,2),(3,3)]:
    first=Counter(); second=Counter()
    for trees in pack([],c):
        if any(s[2]==t[2] and ids[id(s)]>ids[id(t)] for s,t in zip(trees,trees[1:])):
            continue
        sizes=tuple(sorted(len(s[0]) for s in trees))
        first[sizes]+=1
        if screen(trees): second[sizes]+=1
    print("q,h =",q,q+9,"delta-colored heavy forest orbits",
          "after no-tight-leaf bound",sum(first.values()),
          "after common-donor test",sum(second.values()),
          "by surviving component sizes",dict(sorted(second.items())),flush=True)
```
