```python
from collections import Counter, defaultdict, deque
from functools import lru_cache
from itertools import combinations
from fractions import Fraction
import networkx as nx
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_matrix

def prism():
    G = nx.Graph()
    for i in range(3):
        j = (i + 1) % 3
        G.add_edges_from([(i, j), (3+i, 3+j), (i, 3+i)])
        G.add_edges_from((6+i, v) for v in (i, j, 3+i, 3+j))
    return G

def edges(G):
    return sorted(tuple(sorted(e)) for e in G.edges())

def expand(G, p):
    H = nx.Graph()
    H.add_nodes_from(G)
    nxt = len(G)
    odd_interiors = []
    for (u, v), a in zip(edges(G), p, strict=True):
        for L in (2*a, 9-2*a):
            interior = list(range(nxt, nxt + L-1))
            nxt += L-1
            nx.add_path(H, [u, *interior, v])
            if L % 2:
                odd_interiors.append(interior)
    return H, odd_interiors

def odd_girth(H):
    best = float("inf")
    for s in H:
        dist = {(s, 0): 0}
        queue = deque([(s, 0)])
        while queue:
            u, b = queue.popleft()
            d = dist[u, b]
            if d + 1 >= best:
                continue
            for v in H[u]:
                t = (v, 1-b)
                if t not in dist:
                    dist[t] = d+1
                    queue.append(t)
        best = min(best, dist.get((s, 1), best))
    return best

def delta(G, p, z, w):
    E = edges(G)
    h = max(sum(z[v] for v in G if m >> v & 1)
            + sum(a for (u,v), a in zip(E,w) if (m >> u ^ m >> v) & 1)
            for m in range(1 << len(G)))
    return h, 3*sum(z) + 2*sum(q*a-max(a,0) for q,a in zip(p,w)) - 7*h

K = nx.complete_graph(8)
p = [3]*28
H, interior = expand(K, p)
h, gap = delta(K, p, [-1]*8, [1]*28)
# For each terminal mask, maximize on each positively weighted path interior
# separately, explicitly disallowing the neighbors of selected terminals.
def path_alpha(path, left, right):
    a, b = 0, -10**6
    for i in range(len(path)):
        allowed = not ((i == 0 and left) or (i == len(path)-1 and right))
        a, b = max(a,b), a+1 if allowed else -10**6
    return max(a,b)

W = 3*len(K) + sum(map(len, interior))
A = max(3*m.bit_count() + sum(path_alpha(path, m>>u&1, m>>v&1)
        for (u,v),path in zip(edges(K), interior)) for m in range(256))
print("K8 control: (h,Delta,W,A,3W-7A,odd_girth,planar) =",
      (h,gap,W,A,3*W-7*A,odd_girth(H),nx.check_planarity(H)[0]), flush=True)
assert (h,gap,W,A) == (12,4,80,34)

def search_milp(G, seconds):
    E = edges(G)
    n,m = len(G),len(E)
    # x[e,j]: label selector; q[e,j]: w_e times selector; t[e]: positive part.
    z = np.arange(n)
    h = n
    x = np.arange(h+1, h+1+4*m).reshape(m,4)
    q = x + 4*m
    t = np.arange(q.max()+1, q.max()+1+m)
    d = np.arange(t.max()+1, t.max()+1+2*n*n).reshape(n,n,2)
    N = d.max()+1
    lb,ub = np.zeros(N),np.ones(N)
    lb[z] = lb[q] = -1
    ub[h],ub[d] = n+m,9
    for s in range(n):
        ub[d[s,s,0]] = 0
        lb[d[s,s,1]] = 9
    obj = np.zeros(N)
    obj[z],obj[h],obj[q],obj[t] = -3,7,-2*np.arange(1,5),2
    integrality = np.zeros(N, dtype=int)
    integrality[x] = 1
    R,C,V,lo,hi = [],[],[],[],[]
    def row(terms, lower=-np.inf, upper=np.inf):
        r = len(lo)
        for i,a in terms:
            R.append(r); C.append(i); V.append(a)
        lo.append(lower); hi.append(upper)
    for e,(u,v) in enumerate(E):
        row([(i,1) for i in x[e]],1,1)
        row([(i,1) for i in q[e]]+[(t[e],-1)],upper=0)
        for j in range(4):
            for sign in (-1,1):
                row([(q[e,j],sign),(x[e,j],-1)],upper=0)
        for s in range(n):
            for b in (0,1):
                for parity,lengths in [(0,(2,4,6,8)),(1,(7,5,3,1))]:
                    for sign in (-1,1):
                        row([(d[s,u,b],sign),(d[s,v,b^parity],-sign)]
                            +[(i,-a) for i,a in zip(x[e],lengths)],upper=0)
    for mask in range(1<<n):
        terms = [(h,-1)] + [(z[v],1) for v in G if mask>>v&1]
        for e,(u,v) in enumerate(E):
            if (mask>>u ^ mask>>v)&1:
                terms.extend((i,1) for i in q[e])
        row(terms,upper=0)
    mat = coo_matrix((V,(R,C)),shape=(len(lo),N)).tocsc()
    res = milp(obj, integrality=integrality, bounds=Bounds(lb,ub),
               constraints=LinearConstraint(mat,lo,hi),
               options={"time_limit":seconds,"mip_rel_gap":0.0})
    print("Capped prism MILP:",res.message,
          "numerical upper bound on Delta:",-res.mip_dual_bound
          if getattr(res,"mip_dual_bound",None) is not None else None,flush=True)
    if res.x is not None:
        p = list(map(int,1+res.x[x].argmax(axis=1)))
        rat = lambda a: Fraction(float(a)).limit_denominator(10000)
        zz = list(map(rat,res.x[z]))
        ww = list(map(rat,res.x[q].sum(axis=1)))
        H,_ = expand(G,p)
        hh,gg = delta(G,p,zz,ww)
        print("incumbent, checked exactly: p =", ''.join(map(str,p)),
              "odd girth =",odd_girth(H),"h =",hh,"Delta =",gg,flush=True)
        if gg > 0:
            print("separator z,w =",zz,ww,flush=True)

G = prism()
assert nx.check_planarity(G)[0] and len(G)==9 and G.number_of_edges()==21
print("capped prism edge order:",edges(G),flush=True)
search_milp(G,35)

# Enumerate the nine-terminal triangulations by closing under diagonal flips.
# Compute exact treewidth to assess a separate route to rigorous upper bounds:
# compatible distributions on the bags of a tree decomposition.
def triangulations(seed):
    graphs = [seed]
    buckets = defaultdict(list)
    def key(g): return tuple(sorted(d for _,d in g.degree()))
    buckets[key(seed)].append(seed)
    for g in graphs:
        planar,em = nx.check_planarity(g)
        assert planar
        for u,v in edges(g):
            a,b = em[u][v]["cw"],em[u][v]["ccw"]
            if a == b or g.has_edge(a,b):
                continue
            f = g.copy()
            f.remove_edge(u,v); f.add_edge(a,b)
            group = buckets[key(f)]
            if not any(nx.is_isomorphic(f,other) for other in group):
                group.append(f); graphs.append(f)
    return graphs

def optimal_order(g):
    n = len(g); full = (1<<n)-1
    adj = [sum(1<<u for u in g[v]) for v in range(n)]
    @lru_cache(None)
    def opt(gone):
        if gone == full:
            return 0,()
        best = (n+1,())
        for v in range(n):
            if gone>>v&1: continue
            reach = adj[v]
            seen = 0
            while more := (reach & gone & ~seen):
                bit = more & -more
                seen |= bit
                reach |= adj[bit.bit_length()-1]
            degree = (reach & ~gone & ~(1<<v)).bit_count()
            w,tail = opt(gone | (1<<v))
            best = min(best,(max(w,degree),(v,)+tail))
        return best
    return opt(0)

gs = triangulations(G)
orders = [optimal_order(g) for g in gs]
print("capped prism exact treewidth/order:",orders[0])
print("triangulation count and exact treewidth histogram:",
      len(gs),dict(sorted(Counter(w for w,_ in orders).items())))
```
