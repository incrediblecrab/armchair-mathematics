```python
import itertools as it
import math
import shutil
from collections import Counter, defaultdict
from fractions import Fraction
from importlib.util import find_spec

import networkx as nx
import numpy as np
from scipy.optimize import linprog

print("Enumeration tools:", {s: shutil.which(s) for s in
      ("geng", "nauty-geng", "plantri", "c++")}, flush=True)
print("Optional canonicalizers:", {s: find_spec(s) is not None for s in
      ("igraph", "pynauty")}, flush=True)

# Start with the tight part of the census: two disjoint copies of the
# 8-vertex sharp graph. Enumerate *all* additions among their free ports,
# then also test every connected one-vertex deletion of every legal result.
B = [(0,2),(0,3),(1,2),(1,3),(0,4),(4,5),(5,1),(2,6),(6,7),(7,3)]
base = nx.Graph(B + [(u+8,v+8) for u,v in B])
ports = tuple(v for v in range(16) if base.degree(v) < 3)

def matchings(P):
    if not P:
        yield ()
        return
    a, *rest = P
    yield from matchings(rest)
    for i,b in enumerate(rest):
        if not base.has_edge(a,b):
            for M in matchings(rest[:i]+rest[i+1:]):
                yield ((a,b),)+M

classes = defaultdict(list)
def store(G):
    H = nx.convert_node_labels_to_integers(G, ordering="sorted")
    key = (len(H), H.number_of_edges(), nx.weisfeiler_lehman_graph_hash(H))
    if not any(nx.is_isomorphic(H,J) for J in classes[key]):
        classes[key].append(H)
        return True
    return False

for M in matchings(ports):
    if not any((a<8) != (b<8) for a,b in M):
        continue
    H = base.copy()
    H.add_edges_from(M)
    if any(nx.triangles(H).values()) or not nx.check_planarity(H)[0]:
        continue
    if store(H):
        for v in H:
            J = H.copy()
            J.remove_node(v)
            if nx.is_connected(J):
                store(J)

triples = [x for x in range(256) if x.bit_count()==3]
ALL = (1 << len(triples))-1
compat = [[sum(1<<j for j,y in enumerate(triples) if
               ((x&y)==0 if r==1 else 1 <= (x&y).bit_count() <= 2))
           for x in triples] for r in (1,2)]

def constraints(G):
    return [(u,v,1 if G.has_edge(u,v) else 2)
            for u,v in it.combinations(range(len(G)),2)
            if G.has_edge(u,v) or max(G.degree(u),G.degree(v))<3]

def eight(G,C,budget=1500):
    n=len(G)
    rel=[[] for _ in G]
    for u,v,r in C:
        rel[u].append((v,r))
        rel[v].append((u,r))
    D=[ALL]*n
    a,b=max(G.edges, key=lambda e:len(rel[e[0]])+len(rel[e[1]]))
    D[a]=1<<triples.index(7)
    D[b]=1<<triples.index(56)
    def search(D,remaining):
        nonlocal budget
        if not remaining:
            return [triples[x.bit_length()-1] for x in D]
        if budget<=0:
            return
        budget-=1
        u=min(remaining,key=lambda v:(D[v].bit_count(),-len(rel[v]),v))
        rest=remaining-{u}
        options=D[u]
        while options and budget>0:
            bit=options&-options
            options-=bit
            j=bit.bit_length()-1
            F=D.copy()
            F[u]=bit
            for v,r in rel[u]:
                F[v]&=compat[r-1][j]
                if not F[v]:
                    break
            else:
                result=search(F,rest)
                if result is not None:
                    return result
    masks=search(D,set(range(n)))
    if masks is not None:
        assert all(m.bit_count()==3 for m in masks)
        for u,v,r in C:
            k=(masks[u]&masks[v]).bit_count()
            assert (k==0 if r==1 else 1<=k<=2)
    return masks

def rational_law(G,C):
    n=len(G)
    adj=[sum(1<<v for v in G[u]) for u in range(n)]
    inds=[0]
    for u in range(n):
        inds += [s|(1<<u) for s in inds if not s&adj[u]]
    S=np.array(inds,dtype=np.int64)
    X=np.array([(S>>v)&1 for v in range(n)])
    pairs=[(u,v) for u,v,r in C if r==2]
    P=np.array([X[u]*X[v] for u,v in pairs],dtype=np.int8).reshape(len(pairs),len(S))
    E=np.vstack((np.ones(len(S),dtype=int),X))
    # Variables are masses in eighths.
    sol=linprog(np.zeros(len(S)), A_eq=E,b_eq=[8]+[3]*n,
                A_ub=np.vstack((P,-P)) if pairs else None,
                b_ub=[2]*len(P)+[-1]*len(P) if pairs else None,
                method="highs-ds")
    if not sol.success:
        return ("LP status "+str(sol.status),None)
    support=np.flatnonzero(sol.x>0)
    for bound in (10000,1000000,100000000):
        z=[Fraction(float(sol.x[j])).limit_denominator(bound) for j in support]
        d=math.lcm(*(x.denominator for x in z))
        cert=[(inds[j],int(x*d)) for j,x in zip(support,z) if x]
        def mass(mask):
            return sum(c for s,c in cert if s&mask==mask)
        if (all(c>0 for _,c in cert) and mass(0)==8*d
            and all(mass(1<<v)==3*d for v in range(n))
            and all(d<=mass((1<<u)|(1<<v))<=2*d for u,v in pairs)):
            return ("rational",(8*d,cert))
    return ("unreconstructed",None)

counts=Counter()
examples={}
for bucket in classes.values():
    for G in bucket:
        C=constraints(G)
        cert=eight(G,C)
        status="eight"
        if cert is None:
            status,cert=rational_law(G,C)
        n=len(G)
        counts[n,status]+=1
        k=sum(r==2 for _,_,r in C)
        key=(n,status)
        if key not in examples or k>examples[key][0]:
            examples[key]=(k,sorted((min(u,v),max(u,v)) for u,v in G.edges),cert)
        if cert is None:
            print("NEEDS EXACT DECISION:",n,status,sorted(G.edges),flush=True)
print("Distinct classes by order and certificate:",sorted(counts.items()))
for key,example in sorted(examples.items()):
    print("Example (nonadjacent port pairs, edges, certificate):",key,example)
```
