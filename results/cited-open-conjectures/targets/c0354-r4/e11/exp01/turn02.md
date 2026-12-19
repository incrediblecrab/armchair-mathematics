```python
from math import comb
from collections import Counter
from itertools import combinations
from time import monotonic
import numpy as np
import networkx as nx
from scipy.sparse import coo_matrix
from scipy.optimize import linprog

def L(d,h):
    return sum(comb(d,k) for k in range(min(d,h)+1))

def splits(p,q):
    def K(t,e):
        return (1 << (e%2))*L(t+2*(e//2),e//2)
    return [K(p,e)*K(q,8-e) for e in range(9)]

# A vertex is an exact layer, with binom(p,a)binom(q,b) actual sets.
# Forbid mixing layers on a trace if their coordinatewise maxima saturate.
# Conversely, filling the bounding rectangle of any independent set
# retains both pair inequalities, tested separately at their maxima.
pr = [[(u & ((1<<k)-1)).bit_count() for k in range(9)] for u in range(256)]
H = [[max(pr[u][k]+pr[v][k]-k for k in range(9)) for v in range(256)] for u in range(256)]
wt = [u.bit_count() for u in range(256)]
V = [(u,a,b) for u in range(256) for a in range(4) for b in range(4-a)
     if 2*a<=H[u][u] and 2*b<=8-2*wt[u]+H[u][u]]
N = [0]*len(V)
for z,(u,a,b) in enumerate(V):
    for t in range(z):
        v,c,d = V[t]
        if (a+c>H[u][v] or b+d>8-wt[u]-wt[v]+H[u][v]
            or (u==v and max(a,c)+max(b,d)>3)):
            N[z] |= 1<<t
            N[t] |= 1<<z
groups = {}
for k,nb in enumerate(N):
    groups.setdefault(nb,[]).append(k)
groups = list(groups.values())
g = nx.Graph()
g.add_nodes_from(range(len(groups)))
for i,j in combinations(range(len(groups)),2):
    if (N[groups[i][0]] >> groups[j][0]) & 1:
        g.add_edge(i,j)
print("layer vertices, conflict edges, false-twin classes, quotient edges:",
      len(V),sum(t.bit_count() for t in N)//2,len(g),g.number_of_edges(),flush=True)
cs = []
for c in nx.find_cliques(g):
    cs.append(tuple(c))
    if len(cs)>=40000:
        break
if len(cs)==40000:
    # Each retained clique still gives a valid inequality.
    cs.extend(g.edges())
print("clique inequalities by size:", sorted(Counter(map(len,cs)).items()),flush=True)
r,c = zip(*((k,i) for k,C in enumerate(cs) for i in C))
A = coo_matrix((np.ones(len(r),dtype=np.int64),(r,c)),shape=(len(cs),len(g))).tocsr()
bvec = np.ones(len(cs))
D = 10**6
start = monotonic()

def search(p,q,maxnodes):
    w = np.array([sum(comb(p,V[i][1])*comb(q,V[i][2]) for i in grp)
                  for grp in groups],dtype=np.int64)
    M = max(splits(p,q))
    best = 0
    bestset = ()
    nodes = 0
    rootupper = None
    def rec(active,selected,value):
        nonlocal best,bestset,nodes,rootupper
        if not active:
            if value>best:
                best,bestset=value,selected
            return
        if nodes>=maxnodes or monotonic()-start>225:
            raise TimeoutError
        nodes+=1
        ids = sorted(active)
        sub = A[:,ids]
        LP = linprog(-w[ids],A_ub=sub,b_ub=bvec,bounds=(0,1),method="highs")
        assert LP.success, LP.message
        # The floating solver only proposes clique prices. Round them,
        # then cover every remaining vertex deficit by a singleton.
        # This integer certificate is valid regardless of solver error.
        prices = np.maximum(0,np.rint(-D*LP.ineqlin.marginals).astype(np.int64))
        deficits = np.maximum(0,D*w[ids]-sub.T@prices)
        upper = value+int(prices.sum()+deficits.sum())//D
        if nodes==1:
            rootupper=upper
        if upper<=best:
            return
        x = dict(zip(ids,LP.x))
        for order in (sorted(ids,key=lambda i:(x[i],w[i],-i),reverse=True),
                      sorted(ids,key=lambda i:(x[i]*w[i],x[i],-i),reverse=True)):
            take=[]
            allowed=set(active)
            for i in order:
                if i in allowed:
                    take.append(i)
                    allowed.difference_update(g[i])
            score=value+sum(int(w[i]) for i in take)
            if score>best:
                best,bestset=score,selected+tuple(take)
        assert best<=rootupper
        if upper<=best:
            return
        frac = [i for i in ids if 1e-8<x[i]<1-1e-8]
        i = max(frac or ids,key=lambda i:(min(x[i],1-x[i]),len(active.intersection(g[i])),w[i]))
        rec(active.difference(g[i],{i}),selected+(i,),value+int(w[i]))
        rec(active-{i},selected,value)
    complete=True
    try:
        rec({i for i in g if w[i]},(),0)
    except TimeoutError:
        complete=False
    picked = [i for t in bestset for i in groups[t] if comb(p,V[i][1])*comb(q,V[i][2])]
    mask = sum(1<<i for i in picked)
    assert all(not (N[i]&mask) for i in picked)
    print("p q M feasible root-upper nodes exact seconds:",
          p,q,M,best,rootupper,nodes,complete,round(monotonic()-start,2),flush=True)
    if best>M:
        caps={}
        for i in picked:
            u,a,b=V[i]
            c,d=caps.get(u,(0,0))
            caps[u]=(max(a,c),max(b,d))
        assert all(a+c<=H[u][v] and b+d<=8-wt[u]-wt[v]+H[u][v]
                   for u,(a,b) in caps.items() for v,(c,d) in caps.items())
        score=sum(L(p,a)*L(q,b) for a,b in caps.values())
        # Direct pair minima on the filled rectangles, independent of H.
        assert all(max(0,p-a-c)+(u&v).bit_count()>=p and
                   max(0,q-b-d)+8-(u|v).bit_count()>=q
                   for u,(a,b) in caps.items() for v,(c,d) in caps.items())
        print("WITNESS (trace integer, max holes, max ones), low bit first:",
              sorted((u,a,b) for u,(a,b) in caps.items()))
        print("filled integer score and all nine splits:",score,splits(p,q))
        return False
    return True

for p,q in [(2,2),(3,2),(3,3),(4,2),(4,3),(5,2),(4,4),(5,3),(6,2)]:
    if monotonic()-start>225 or not search(p,q,160):
        break
```
