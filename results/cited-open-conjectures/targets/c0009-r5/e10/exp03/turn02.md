```python
from itertools import combinations
from time import monotonic
import networkx as nx
from pysat.solvers import Cadical195

# The published edge list is unavailable. Quantify over S instead:
# UNSAT then excludes the published join too. SAT must identify its seed.
start = monotonic()
def matrix(n):
    return [[0]*n for _ in range(n)]

class Instance:
    def __init__(self):
        self.nv = 0
        self.cnf = []
    def new(self):
        self.nv += 1
        return self.nv
    def avoidance(self, E):
        n = len(E)
        # R_t(u,v): a red inward alternating path of t edges starts u,v.
        R = {(u,v):-E[u][v] for u in range(n) for v in range(n) if u != v}
        for t in range(2,6):
            nxt = {}
            for i,j in combinations(range(n),2):
                if j-i < t:
                    continue
                for u,v in ((i,j),(j,i)):
                    tail = []
                    if t < 5:
                        nxt[u,v] = self.new()
                        tail = [nxt[u,v]]
                    for k in range(i+1,j):
                        if (v,k) in R:
                            self.cnf.append([E[u][v], -R[v,k]] + tail)
            R = nxt
        # B_t(i,j): a blue increasing path of exactly t edges joins i to j.
        B = {(i,j):E[i][j] for i,j in combinations(range(n),2)}
        bylen = {1:B}
        for t in (2,3):
            nxt = {}
            for i,j in combinations(range(n),2):
                if j-i < t:
                    continue
                z = nxt[i,j] = self.new()
                for k in range(i+t-1,j):
                    self.cnf.append([-B[i,k], -E[k][j], z])
            B = bylen[t] = nxt
        for i,j in combinations(range(n),2):
            for k in range(i+2,j-2):
                self.cnf.append([-E[i][j], -bylen[2][i,k], -bylen[3][k,j]])

def counts(A):
    f = r = b = total = 0
    for i,j,k,l,m,n in combinations(range(len(A)),6):
        total += 1
        if not A[i][n] and not A[j][m] and not A[k][l]:
            f += not (A[j][n] or A[k][m])
            r += not (A[i][m] or A[j][l])
        b += bool(A[i][j] and A[j][k] and A[k][l] and A[l][m] and A[m][n] and A[i][n])
    return total,(f,r,b)

def emit(label,E,model):
    vals = set(v for v in model if v>0)
    A = [[e in vals for e in row] for row in E]
    total, c = counts(A)
    assert c == (0,0,0), (label,c)
    G = nx.Graph()
    G.add_nodes_from(range(len(A)))
    G.add_edges_from((i,j) for i,j in combinations(range(len(A)),2) if A[i][j])
    print(label, "independent scan:",total,c,"blue graph6:",
          repr(nx.to_graph6_bytes(G,header=False).strip().decode()),flush=True)
    return A

def timed(s,secs,assumptions=()):
    until = monotonic()+secs
    while monotonic()<until:
        s.conf_budget(3000)
        answer = s.solve_limited(assumptions=list(assumptions))
        if answer is not None:
            return answer
    return None

base = Instance()
S = matrix(26)
for i,j in combinations(range(26),2):
    S[i][j] = S[j][i] = base.new()
base.avoidance(S)

# Obtain a verified control seed, if easy, to enable fixed-interface tests
# even if the stronger, existential-seed instances time out.
control = None
with Cadical195(bootstrap_with=base.cnf) as s:
    for label, assumptions, secs in (
        ("banded", [S[i][j] for i,j in combinations(range(26),2) if 5<=j-i<=18], 8),
        ("short red", [-S[i][j] for i,j in combinations(range(26),2) if j-i<=2], 8),
        ("free", [], 20)):
        out = timed(s,secs,assumptions)
        print("control seed construction",label,out,flush=True)
        if out is True:
            control = emit("independently generated K26 (not attributed to Table 8)", S, s.get_model())
            break

for parity,offset in ((0,0),(0,12),(1,0),(1,12)):
    inst = Instance()
    inst.nv = base.nv
    inst.cnf = base.cnf.copy()
    V = list(range(parity,26,2)) + list(range(offset,offset+14))
    E = matrix(27)
    for i,j in combinations(range(27),2):
        E[i][j] = E[j][i] = inst.new() if i<13<=j else S[V[i]][V[j]]
    inst.avoidance(E)
    with Cadical195(bootstrap_with=inst.cnf) as s:
        if control is not None:
            fixed = sorted({S[V[i]][V[j]]*(1 if control[V[i]][V[j]] else -1)
                            for i,j in combinations(range(27),2) if not i<13<=j})
            fixed_ans = timed(s,3,fixed)
            print("control fixed cores",parity,offset,fixed_ans,flush=True)
            if fixed_ans is True:
                emit("K27 fixed-control counterexample",E,s.get_model())
        ans = timed(s,min(46,max(0,263-(monotonic()-start))))
        print("all avoiding seeds",parity,offset,"result",ans,
              "vars",inst.nv,"clauses",len(inst.cnf),
              "conflicts",s.accum_stats()["conflicts"],flush=True)
        if ans is True:
            model = s.get_model()
            emit("K26 seed of existential model",S,model)
            emit("K27 counterexample",E,model)
            break
```
