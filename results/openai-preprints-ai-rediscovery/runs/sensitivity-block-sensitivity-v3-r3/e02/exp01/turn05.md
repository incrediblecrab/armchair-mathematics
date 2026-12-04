```python
from collections import Counter
from functools import reduce
from math import gcd
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# Enlarge every projected star by one common reference vertex a, possibly
# far from its center. Conditional on f(a)=c, average only over permutations
# fixing a. Thus pinning this ONE vertex never assumes equal colors on its
# original orbit. If the branch is impossible, however, every genuine table
# must have the opposite color throughout the original orbit, by relabeling.
start = monotonic()
forced = {():0, (1,):0, (2,):0, (3,):1, (1,3):1}
# (1,3) is forced: all three erasures at a lone complete triple disagree.

def model(anchor, R):
    pop = Counter((0,)*(10-len(anchor)) + anchor)
    groups = sorted(pop)
    # Row code 4*x+y: x occupied coordinates inside the reference row
    # subset, y outside. Rows with equal reference occupancy are permutable.
    zero = tuple((0,)*pop[a] for a in groups)
    ref = tuple((4*a,)*pop[a] for a in groups)
    V, ids, weight = [zero], {zero:0}, [0]
    neighbors, keys, edges = [], [], {}
    for i, v in enumerate(V):
        adj = Counter()
        keys.append(tuple(sorted(z//4+z%4 for row in v for z in row if z)))
        for g,(a,row) in enumerate(zip(groups,v)):
            for z,h in Counter(row).items():
                x,y = divmod(z,4)
                for step,m,up in ((4,a-x,1),(-4,x,-1),
                                  (1,3-a-y,1),(-1,y,-1)):
                    if not m or weight[i]+up>R: continue
                    w = list(row)
                    w[w.index(z)] += step
                    u = v[:g]+(tuple(sorted(w)),)+v[g+1:]
                    if u not in ids:
                        ids[u] = len(V)
                        V.append(u)
                        weight.append(weight[i]+up)
                    j = ids[u]
                    adj[j] += h*m
                    edge = (min(i,j),max(i,j))
                    edges.setdefault(edge,len(edges))
        neighbors.append(adj)

    nv = len(V)
    delta = nv+len(edges)
    rr,cc,vv,b,names = [],[],[],[],[]
    def add(name, terms, rhs):
        idx = len(b)
        for k,t in terms:
            if t:
                rr.append(idx); cc.append(k); vv.append(t)
        b.append(rhs); names.append(name)

    for (i,j),e in edges.items():
        add("edge upper",[(nv+e,1),(i,-1)],0)
        add("edge upper",[(nv+e,1),(j,-1)],0)
    for i,D in enumerate(neighbors):
        common = [(nv+edges[min(i,j),max(i,j)],-h) for j,h in D.items()]
        common.append((delta,-1))
        add("center 1",common+[(i,sum(D.values())-3)],0)
        add("center 0",common+[(i,3)]+list(D.items()),3)

    A = coo_matrix((vv,(rr,cc)),shape=(len(b),delta+1),
                   dtype=np.int64).tocsr()
    b = np.array(b,dtype=np.int64)
    obj = np.zeros(delta+1); obj[-1] = 1
    def branch(c):
        lo = np.zeros(delta,dtype=np.int64)
        hi = np.ones(delta,dtype=np.int64)
        for i,k in enumerate(keys):
            if k in forced: lo[i]=hi[i]=forced[k]
        lo[ids[ref]]=hi[ids[ref]]=c
        result = linprog(obj,A_ub=A,b_ub=b,
                         bounds=list(zip(lo,hi))+[(0,30)],
                         method="highs",options={"time_limit":7})
        if not result.success: return "undetermined"
        if result.fun<=1e-9: return "not excluded"
        raw = np.maximum(0,-result.ineqlin.marginals)
        for scale in (10,1000,10**6,10**9,10**12):
            y = [int(round(q*scale)) for q in raw]
            div = reduce(gcd,y,0)
            if div>1: y = [q//div for q in y]
            col = [0]*delta
            rhs, kinds = 0, Counter()
            for j,q in enumerate(y):
                if not q: continue
                rhs += q*int(b[j]); kinds[names[j]] += 1
                for l in range(A.indptr[j],A.indptr[j+1]):
                    k = A.indices[l]
                    if k!=delta: col[k] += q*int(A.data[l])
            lower = sum(t*int(lo[k] if t>=0 else hi[k]) for k,t in enumerate(col))
            if lower>rhs:
                print("  integer certificate:",lower,">",rhs,dict(kinds),flush=True)
                return "excluded"
        return "uncertified positive slack"
    return len(V),branch

anchors = [(1,1),(1,2),(2,2),(1,1,1),(2,3),(1,1,3),(1,1,2),
           (1,2,2),(3,3),(2,2,2),(1,2,3),(2,2,3),(2,2,2,2)]
def search():
    for R in (8,10,13):
        for a in anchors:
            if a in forced: continue
            if monotonic()-start>235: return
            nv,branch = model(a,R)
            natural = int(3 in a)
            # At R=8 the block-completion OR realizes the natural branch.
            for c in ([1-natural] if R==8 else [1-natural,natural]):
                status = branch(c)
                print("R",R,"anchor",a,"center orbits",nv,"color",c,status,flush=True)
                if status=="excluded":
                    if R>8 and branch(1-c)=="excluded":
                        print("BOTH BRANCHES EXCLUDED for ten minimal triples",flush=True)
                        return
                    forced[a] = 1-c
                    break
search()
print("forced original orbit colors:",forced)
```
