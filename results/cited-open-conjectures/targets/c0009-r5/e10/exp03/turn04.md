```python
from itertools import combinations
from time import monotonic
import networkx as nx
from pysat.solvers import Cadical195

# Find how much of the interface is needed for the all-seed exclusion.
# Keep every blue cycle. Keep red paths with at most w crossing edges.
# For an inward path the crossing edges form a prefix, so it suffices to
# require edge w+1 to be internal (unless w=5).
class CNF:
    def __init__(self):
        self.n = 0
        self.cl = []
    def new(self):
        self.n += 1
        return self.n
    def edges(self, n, make):
        E = [[0]*n for _ in range(n)]
        for i,j in combinations(range(n),2):
            E[i][j] = E[j][i] = make(i,j)
        return E
    def avoid(self, E, w=5):
        n = len(E)
        def eligible(t,i,j):
            return w==5 or t!=5-w or not (i<13<=j)
        pairs = list(combinations(range(n),2))
        D = {(u,v):-E[u][v] for i,j in pairs if eligible(1,i,j)
             for u,v in ((i,j),(j,i))}
        for t in range(2,6):
            nxt = {}
            for i,j in pairs:
                if j-i<t or not eligible(t,i,j):
                    continue
                for u,v in ((i,j),(j,i)):
                    tail = []
                    if t<5:
                        nxt[u,v] = self.new()
                        tail = [nxt[u,v]]
                    for k in range(i+1,j):
                        if (v,k) in D:
                            self.cl.append([E[u][v],-D[v,k]]+tail)
            D = nxt
        B = {1:{(i,j):E[i][j] for i,j in pairs}}
        for t in (2,3):
            B[t] = {}
            for i,j in pairs:
                if j-i>=t:
                    z = B[t][i,j] = self.new()
                    for k in range(i+t-1,j):
                        self.cl.append([-B[t-1][i,k],-E[k][j],z])
        for i,j in pairs:
            for k in range(i+2,j-2):
                self.cl.append([-E[i][j],-B[2][i,k],-B[3][k,j]])

def scan(E,pos,cut):
    A = [[e in pos for e in row] for row in E]
    f,r = [0]*6,[0]*6
    blue = 0
    fw = (0,1,3,5,4,2,0)
    rv = (0,2,4,5,3,1,0)
    for i,j,k,l,m,n in combinations(range(len(E)),6):
        blue += A[i][j] and A[j][k] and A[k][l] and A[l][m] and A[m][n] and A[i][n]
        if not (A[i][n] or A[j][m] or A[k][l]):
            h = sum(v<cut for v in (i,j,k,l,m,n))
            f[fw[h]] += not (A[n][j] or A[m][k])
            r[rv[h]] += not (A[i][m] or A[j][l])
    G = nx.Graph()
    G.add_nodes_from(range(len(E)))
    G.add_edges_from((i,j) for i,j in combinations(range(len(E)),2) if A[i][j])
    return f,r,blue,nx.to_graph6_bytes(G,header=False).strip().decode()

base = CNF()
S = base.edges(26,lambda i,j:base.new())
base.avoid(S)
for p,o in ((0,0),(0,12),(1,0),(1,12)):
    labels = list(range(p,26,2))+list(range(o,o+14))
    for w in (1,2,3,4):
        F = CNF()
        F.n,F.cl = base.n,base.cl.copy()
        E = F.edges(27,lambda i,j:F.new() if i<13<=j else S[labels[i]][labels[j]])
        F.avoid(E,w)
        with Cadical195(bootstrap_with=F.cl) as solver:
            end = monotonic()+15
            ans = None
            while ans is None and monotonic()<end:
                solver.conf_budget(2500)
                ans = solver.solve_limited()
            print("parity offset max_cross",p,o,w,"SAT?",ans,
                  "vars clauses",F.n,len(F.cl),
                  "conflicts",solver.accum_stats()["conflicts"],flush=True)
            if ans is False:
                break
            if ans is True:
                pos = set(v for v in solver.get_model() if v>0)
                sf,sr,sb,seed = scan(S,pos,26)
                f,r,b,join = scan(E,pos,13)
                assert not (sum(sf)+sum(sr)+sb+sum(f[:w+1])+sum(r[:w+1])+b)
                print("verified seed",repr(seed),"join counts F,R by width and C",f,r,b,
                      flush=True)
                if not (sum(f)+sum(r)+b):
                    print("COUNTEREXAMPLE blue graph6",repr(join),flush=True)
                    raise SystemExit
```
