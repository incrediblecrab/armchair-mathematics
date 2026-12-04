```python
import time, math
from fractions import Fraction as Q
import numpy as np
import networkx as nx
from scipy.optimize import linprog

E = sorted(tuple(sorted(e)) for e in nx.icosahedral_graph().edges())
L = (2,4,1,1,5,5,5,1,1,5,1,1,5,5,1,2,4,5,1,5,1,1,1,5,1,5,1,1,1,1)
H = {5,7,8,10,11,17,18,20,21,22,24,25,26,27,28,29}
G = nx.empty_graph(12)
w0 = [int(i not in (0,3)) for i in range(12)]
paths = []
for i, ((u,v),l) in enumerate(zip(E,L)):
    p = [u] + list(range(len(w0),len(w0)+l-1)) + [v]
    w0.extend([int(i in H)]*(l-1))
    nx.add_path(G,p)
    paths.append(p)
for i in (5,17,25):
    a,y,b = paths[i][1:4]
    z = len(G)
    w0.extend([w0[y]]*5)
    G.add_edges_from(((a,z),(b,z)))
    nx.add_path(G,[y,z+1,z+2,z+3,z+4,z])

F = [(0,7),(1,6),(2,8),(3,6),(3,40),(4,44),(7,52),(21,61),
     (45,66),(56,57),(58,70),(4,48)]
J = G.copy()
wr = w0.copy()
for u,v in F:
    j = len(J)
    J.remove_edge(u,v)
    nx.add_path(J,[u,j,j+1,v])
    wr.extend([min(w0[u],w0[v])]*2)

def oddgirth(g):
    cover = nx.Graph()
    for u,v in g.edges():
        for b in (0,1):
            cover.add_edge((u,b),(v,1-b))
    return min(nx.shortest_path_length(cover,(v,0),(v,1)) for v in g)

# Bucket elimination is an exact MWIS oracle when its input is integral.
class Oracle:
    def __init__(self,g):
        self.n = n = len(g)
        adj = [set(g[v]) for v in range(n)]
        pre = [[] for _ in range(n)]
        self.order = []
        self.rec = {}
        rem = set(range(n))
        while rem:
            v = min(rem,key=lambda v:(sum(len(adj[v]-adj[u]-{u})
                                          for u in adj[v]),len(adj[v]),v))
            S = sorted(adj[v])
            M = np.arange(1<<len(S))
            block = sum(1<<j for j,u in enumerate(S) if g.has_edge(u,v))
            self.rec[v] = (S,(M&block)==0,[])
            self.order.append(v)
            rem.remove(v)
            for u in S:
                adj[u].update(adj[v]-{u})
                adj[u].remove(v)
        rank = {v:i for i,v in enumerate(self.order)}
        self.roots = []
        for u in self.order:
            U = self.rec[u][0]
            if not U:
                self.roots.append(u)
                continue
            v = min(U,key=rank.get)
            S = self.rec[v][0]
            M = np.arange(1<<len(S))
            I = np.zeros(len(M),dtype=int)
            for j,t in enumerate(U):
                if t!=v:
                    I |= ((M>>S.index(t))&1)<<j
            self.rec[v][2].append((u,I,I|(1<<U.index(v))))
        self.adj = [sum(1<<t for t in g[v]) for v in range(n)]

    def price(self,w):
        w = np.asarray(w)
        D,K = {},{}
        for v in self.order:
            S,ok,children = self.rec[v]
            a = np.zeros(len(ok),dtype=w.dtype)
            b = np.full(len(ok),w[v],dtype=w.dtype)
            for u,I,J in children:
                a += D[u][I]
                b += D[u][J]
            K[v] = ok & (b>=a)
            D[v] = np.where(K[v],b,a)
        m = 0
        for v in reversed(self.order):
            i = sum(((m>>t)&1)<<j for j,t in enumerate(self.rec[v][0]))
            if K[v][i]: m |= 1<<v
        for v in self.order:
            if not self.adj[v]&m: m |= 1<<v
        val = sum(D[v][0] for v in self.roots)
        return val,m

class PricingLP:
    def __init__(self,g):
        self.o = Oracle(g)
        self.n = len(g)
        self.rows = {1<<v for v in range(len(g))}
        rng = np.random.default_rng(42)
        for _ in range(200):
            self.rows.add(self.o.price(rng.random(self.n))[1])

    def solve(self,d):
        # Restricted independent-set covers give genuine upper bounds even
        # before pricing has converged. The lower bound needs exact pricing.
        d = np.asarray(d,dtype=int)
        while True:
            masks = sorted(self.rows)
            B = np.array([[(m>>j)&1 for j in range(self.n)] for m in masks],
                         dtype=np.uint8)
            res = linprog(-d,A_ub=B,b_ub=np.ones(len(B)),method="highs-ds")
            assert res.success
            val,m = self.o.price(res.x)
            if val <= 1+1e-8: break
            assert m not in self.rows
            self.rows.add(m)
        lam = [Q(float(max(0.,-x))).limit_denominator(10**5)
               for x in res.ineqlin.marginals]
        cov = [Q(0)]*self.n
        for l,m in zip(lam,masks):
            if l:
                assert all(not(m>>v&1) or not(self.o.adj[v]&m)
                           for v in range(self.n))
                while m:
                    b = m&-m
                    cov[b.bit_length()-1] += l
                    m -= b
        upper = sum(lam)+sum(max(0,int(t)-x) for t,x in zip(d,cov))
        ww = [Q(float(max(0.,x))).limit_denominator(10**5) for x in res.x]
        den = math.lcm(*(x.denominator for x in ww))
        wi = [int(x*den) for x in ww]
        dtype = np.int64 if sum(wi)<2**60 else object
        av,_ = self.o.price(np.array(wi,dtype=dtype))
        A = int(av)
        lower = Q(sum(int(t)*x for t,x in zip(d,wi)),A)
        assert lower <= upper
        return lower,upper,wi,A

print("selected repaired graph: n,m,planar,odd girth:",
      len(J),J.number_of_edges(),nx.check_planarity(J)[0],oddgirth(J),flush=True)
rp = PricingLP(J)
Ar = int(rp.o.price(wr)[0])
print("reference repaired W,A,score:",sum(wr),Ar,3*sum(wr)-7*Ar,flush=True)
lo,hi,wi,A = rp.solve([1]*len(J))
print("exact repaired chi_f interval:",lo,hi,"weights:",wi,"A:",A,flush=True)

# Exact joint price over all cheaper-endpoint branches of this actual F.
# No w_u <= w_v constraints are needed: maximizing over the two linear
# objectives gives precisely the subtraction of min(w_u,w_v).
lp = PricingLP(G)
best = Q(3*sum(w0)-sum(min(w0[u],w0[v]) for u,v in F),int(lp.o.price(w0)[0]))
bestw = w0
bestA = int(lp.o.price(w0)[0])
stack = [([3]*len(G),tuple(F))]
nodes = closed = 0
start = time.monotonic()
while stack and time.monotonic()-start<155:
    d,rest = stack.pop()
    lo,hi,wi,A = lp.solve(d)
    nodes += 1
    actual = Q(3*sum(wi)-sum(min(wi[u],wi[v]) for u,v in F),A)
    if actual > best: best,bestw,bestA = actual,wi,A
    if hi <= best:
        closed += 1<<len(rest)
        continue
    assert rest, (lo,hi,best)
    u,v = max(rest,key=lambda e:min(wi[i] for i in e))
    rr = tuple(e for e in rest if e!=(u,v))
    for j in (u,v):
        dd = d.copy()
        dd[j] -= 1
        stack.append((dd,rr))
print("fixed-F orientations certified, LP nodes, outstanding subtrees:",
      closed,nodes,len(stack))
print("fixed-F best normalized score:",best-7,"W,A,cost:",
      sum(bestw),bestA,sum(min(bestw[u],bestw[v]) for u,v in F))
print("fixed-F maximizing weights if all orientations certified:",bestw)
```
