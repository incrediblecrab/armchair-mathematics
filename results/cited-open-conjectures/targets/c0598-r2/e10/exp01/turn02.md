```python
from itertools import combinations
from collections import Counter
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pathlib import Path
import tempfile, time

# Test the largest internal degree first. Number h=0, H-N[h]=1..13-d,
# the d neighbors of h next, followed by the entrances and finally g.
class Search:
    def __init__(self, K, d, ports):
        self.S = Solver(name="cadical195")
        self.top = 1
        self.S.add_clause([1])
        self.n = n = 15 + ports
        self.g = g = n-1
        self.ports = ports
        self.d = d
        self.k = k = 13-d
        self.K = K
        self.B = B = list(range(k+1,14))
        self.A = A = [[-1]*n for _ in range(n)]
        for i,j in combinations(range(n),2):
            if j == g:
                a = 1 if i >= 14 else -1
            elif i == 0 and j < 14:
                a = 1 if j > k else -1
            elif i == 0 and d == 8:
                a = -1
            elif 1 <= i < j <= k:
                a = 1 if K.has_edge(i-1,j-1) else -1
            else:
                a = self.var()
            A[i][j] = A[j][i] = a
        for i in range(n):
            self.cap(A[i],8)
            if i < 14:
                self.cap(A[i][:14],d)
        for z in range(14,g):
            self.cl(A[z][:14])
        # Every component of K must meet N(h).
        for C in nx.connected_components(K):
            self.cl([A[u+1][v] for u in C for v in B])
        # Full transposition lex leaders. The first changed edge in
        # row-major upper-triangle order compares these two columns.
        for group in (B,list(range(14,g))):
            for i,j in combinations(group,2):
                prefix = 1
                for l in range(n):
                    if l in (i,j): continue
                    a,b = A[l][i],A[l][j]
                    if a == b: continue
                    self.cl([-prefix,-a,b])
                    t = self.var()
                    self.cl([-prefix,-a,-b,t])
                    self.cl([-prefix,a,b,t])
                    prefix = t
        self.paths = set()
        self.seed_paths()
        self.game()

    def var(self):
        self.top += 1
        return self.top

    def cl(self,lits):
        c = set(lits)
        if 1 in c or any(-l in c for l in c): return
        c.discard(-1)
        self.S.add_clause(list(c))

    def cap(self,ls,b):
        b -= ls.count(1)
        v = [x for x in ls if abs(x)>1]
        if b < 0:
            self.cl([])
        elif b < len(v):
            enc = CardEnc.atmost(v,b,top_id=self.top,encoding=EncType.seqcounter)
            self.top = max(self.top,enc.nv)
            for c in enc.clauses: self.S.add_clause(c)

    def forbid(self,p):
        p = min(tuple(p),tuple(p[::-1]))
        if p in self.paths: return
        self.paths.add(p)
        self.cl([(-1 if j==i+1 else 1)*self.A[p[i]][p[j]]
                 for i,j in combinations(range(6),2)])

    def seed_paths(self):
        # Preload every possible P6 on the known core and at most two
        # interchangeable vertices (neighbors of h and/or entrances).
        n,A = self.n,self.A
        def rec(p,other):
            if len(p)==6:
                if p[0]<p[-1]: self.forbid(p)
                return
            for v in range(n):
                more = other + int(self.k<v<self.g)
                if more>2 or v in p: continue
                if p and (A[p[-1]][v]==-1 or any(A[u][v]==1 for u in p[:-1])): continue
                rec(p+[v],more)
        rec([],0)

    def game(self):
        # E[p,q,r]: robber can evade from this cops-to-move state.
        # F[p,q,r]: some legal robber reply belongs to E[p,q,*].
        # Factor the simultaneous cop move into its two coordinates.
        n,A = self.n,self.A
        E,F = {},{}
        for p in range(n):
            for q in range(p,n):
                row = []
                for r in range(14):
                    if r in (p,q) or A[p][r]==1 or A[q][r]==1:
                        e = -1
                    else:
                        e = self.var()
                        self.cl([-e,-A[p][r]])
                        self.cl([-e,-A[q][r]])
                    E[p,q,r] = E[q,p,r] = e
                    row.append(e)
                self.cl(row)
                for r in range(14):
                    f = self.var()
                    F[p,q,r] = F[q,p,r] = f
                    opts = [row[r]]
                    for t in range(14):
                        a = A[r][t]
                        if a==-1 or row[t]==-1: continue
                        if a==1: opts.append(row[t])
                        else:
                            w = self.var()
                            self.cl([-w,a]); self.cl([-w,row[t]])
                            opts.append(w)
                    self.cl([-f,*opts])
        for i in range(n):
            for q in range(n):
                for r in range(14):
                    m = self.var()
                    for p in range(n):
                        e = E[p,q,r]
                        a = 1 if p==i else A[p][i]
                        if e!=-1 and a!=-1: self.cl([-e,-a,m])
                    for j in range(n):
                        a = 1 if q==j else A[q][j]
                        if a!=-1: self.cl([-m,-a,F[i,j,r]])

    def run(self,seconds):
        start = time.monotonic()
        it = 0
        while time.monotonic()-start < seconds:
            self.S.conf_budget(1800)
            status = self.S.solve_limited()
            if status is None: continue
            if not status: return "UNSAT",it
            it += 1
            m = set(self.S.get_model())
            ns = [{j for j,x in enumerate(row) if x in m} for row in self.A]
            bad = []
            def rec(p,avail):
                if len(p)==6:
                    if p[0]<p[-1]: bad.append(tuple(p))
                    return
                for v in ns[p[-1]] & avail:
                    rec(p+[v],avail-ns[p[-1]])
            for i in range(self.n):
                rec([i],set(range(self.n))-{i})
            if not bad:
                return "MODEL", [sum(1<<j for j in s) for s in ns]
            for p in bad: self.forbid(p)
        return "LIMIT",it

def dismantlable(G):
    G = G.copy()
    while len(G)>1:
        N = {i:set(G[i])|{i} for i in G}
        x = next((i for i in G if any(i!=j and N[i]<=N[j] for j in G)),None)
        if x is None: return False
        G.remove_node(x)
    return True

def cases(d):
    return [(i,K) for i,K in enumerate(nx.graph_atlas_g()) if len(K)==13-d
            and any(not dismantlable(K.subgraph(c)) for c in nx.connected_components(K))]

if __name__=="__main__":
    with tempfile.NamedTemporaryFile(mode="w",suffix=".py",prefix="res14_",dir=".",delete=False) as out:
        out.write(Path("script.py").read_text())
        print("helper",Path(out.name).name,flush=True)
    print("degree 8 atlas cases",[(i,list(K.edges())) for i,K in cases(8)],flush=True)
    for i,K in cases(8):
        s = Search(K,8,1)
        print("K",i,"one entrance",s.run(12),"seed+learned paths",len(s.paths),flush=True)
        s.S.delete()
```
