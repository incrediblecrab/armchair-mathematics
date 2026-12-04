```python
from collections import Counter
from fractions import Fraction as F
from math import lcm
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

def edge(u, v):
    return tuple(sorted((u, v)))

def submasks(vertices):
    masks = [0]
    for v in sorted(vertices):
        masks += [s | (1 << v) for s in masks]
    return masks

def exact_vector(x):
    q = [F(float(t)).limit_denominator(10**6) for t in x]
    d = lcm(*(t.denominator for t in q))
    return [int(t*d) for t in q], d

def exact_mult(A, x):
    if max(map(abs, x), default=0) * max(A.shape) < 2**61:
        return (A @ np.array(x, dtype=np.int64)).tolist()
    A = A.tocsr()
    return [sum(int(a)*x[j] for a,j in zip(
        A.data[A.indptr[i]:A.indptr[i+1]], A.indices[A.indptr[i]:A.indptr[i+1]]))
        for i in range(A.shape[0])]

def test(G, groups, name):
    # Consistent independent-set laws on tree-decomposition bags glue exactly:
    # condition a child's law on its intersection with its parent.
    width, tree = nx.approximation.treewidth_min_fill_in(G)
    bags = sorted(tree, key=lambda B: tuple(sorted(B)))
    bi = {B:i for i,B in enumerate(bags)}
    edges = sorted(edge(u,v) for u,v in G.edges())
    ei = {e:i for i,e in enumerate(edges)}
    vowner = {v:next(i for i,B in enumerate(bags) if v in B) for v in G}
    eowner = [next(i for i,B in enumerate(bags) if u in B and v in B) for u,v in edges]
    n = len(G)
    assert set(G) == set(range(n))
    rhs = [7] + [3]*n
    sep = [[] for _ in bags]
    for B,C in tree.edges:
        S = B & C
        bits = sum(1 << v for v in S)
        rows = {s:len(rhs)+j for j,s in enumerate(submasks(S))}
        rhs.extend([0]*len(rows))
        sep[bi[B]].append((1,bits,rows))
        sep[bi[C]].append((-1,bits,rows))
    rr, cc, vv, bad, scored = [], [], [], [], []
    for i,B in enumerate(bags):
        local = [(j,(1<<u)|(1<<v)) for j,(u,v) in enumerate(edges) if u in B and v in B]
        own = [v for v in B if vowner[v] == i]
        for s in submasks(B):
            broken = [j for j,m in local if s&m == m]
            if len(broken)>1:
                continue
            j = broken[0] if broken else -1
            col = len(bad)
            bad.append(j)
            scored.append(j if j>=0 and eowner[j]==i else -1)
            entries = ([(0,1)] if i==0 else []) + [(1+v,1) for v in own if s>>v&1]
            entries += [(rows[s&bits],sign) for sign,bits,rows in sep[i]]
            for r,t in entries:
                rr.append(r); cc.append(col); vv.append(t)
    A = coo_matrix((vv,(rr,cc)),shape=(len(rhs),len(bad)),dtype=np.int64).tocsc()
    bad, scored = np.array(bad), np.array(scored)
    def solve(j):
        keep = (bad==-1) | (bad==j)
        a = A[:,keep]
        c = (scored[keep]==j).astype(np.int64) if j>=0 else np.zeros(a.shape[1],dtype=np.int64)
        res = linprog(-c,A_eq=a,b_eq=rhs,method="highs-ds")
        assert res.success, res.message
        x,p = exact_vector(res.x)
        y,q = exact_vector(-res.eqlin.marginals)
        assert min(x)>=0 and exact_mult(a,x)==[t*p for t in rhs]
        assert all(t>=q*int(w) for t,w in zip(exact_mult(a.T,y),c))
        primal = F(sum(t for t,w in zip(x,c) if w),p)
        dual = F(sum(t*w for t,w in zip(y,rhs)),q)
        assert primal==dual
        return primal
    assert solve(-1)==0  # undeleted, hence simultaneous zero-overlap witness
    ans = {e:solve(ei[e]) for e in edges}
    assert nx.check_planarity(G)[0]
    lift = nx.Graph()
    for u,v in edges:
        for i in (0,1):
            lift.add_edge((u,i),(v,1-i))
    og = min(nx.shortest_path_length(lift,(u,0),(u,1)) for u in G)
    print(name, "vertices",n,"edges",len(edges),"odd girth",og,"width",width,
          "exact U histogram",dict(sorted(Counter(map(str,ans.values())).items())),flush=True)
    if groups:
        for i,path in enumerate(groups):
            values = [str(ans[edge(u,v)]) for u,v in zip(path,path[1:])]
            print(i, " ".join(values),flush=True)
    print("below 5/6:", [(e,str(U)) for e,U in ans.items() if U<F(5,6)],flush=True)

base = [2,4,1,1,5,5,5,1,1,5,1,1,5,5,1,2,4,5,1,5,1,1,1,5,1,5,1,1,1,1]
inc = {2,5,6,12,14,15,17,24,29}
I = nx.Graph()
I.add_nodes_from(range(12))
paths = []
cur = 12
for i,(u,v) in enumerate(sorted(edge(u,v) for u,v in nx.icosahedral_graph().edges())):
    L = base[i]+2*(i in inc)
    path = [u,*range(cur,cur+L-1),v]
    cur += L-1
    nx.add_path(I,path)
    paths.append(path)
test(I,paths,"reference icosahedral subdivision, k=3")

G = nx.cycle_graph(9)
y = 0
for d in range(2,6):
    u,v = sorted(G[y])
    z = len(G)
    G.add_edges_from([(z,u),(z,v)])
    nx.add_path(G,[y,*range(z+1,z+7),z])
    y = z+3
    test(G,None,"sharp nested depth "+str(d))
```
