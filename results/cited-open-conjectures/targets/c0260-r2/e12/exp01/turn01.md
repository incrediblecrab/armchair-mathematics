```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="packing-cert-", dir=".")).resolve()
print("WORK", work, flush=True)
src = r'''
from itertools import combinations
from functools import lru_cache
from pathlib import Path
from time import monotonic
import hashlib
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc

HERE = Path(__file__).resolve().parent

class Case:
    def __init__(self, lengths, mode):
        self.lengths, self.mode = tuple(lengths), mode
        self.n = n = sum(lengths)
        assert (len(lengths), mode) in ((1,"past"), (1,"root"), (2,"pair"))
        assert mode != "root" or lengths[0] % 2 == 0
        self.cycles = []
        self.edges = []
        self.prev = []
        self.side = []
        for s, k in enumerate(lengths):
            a = len(self.edges)
            cyc = list(range(a,a+k))
            self.cycles.append(cyc)
            self.side.extend([s]*k)
            for i,v in enumerate(cyc):
                self.edges.append((v,cyc[(i+1)%k]))
                self.prev.append(cyc[i-1])
        self.options = [None]
        self.at = [[] for _ in range(n)]
        passes, futures, joins = [], [], []
        def option(key, vertices):
            b = len(self.options)
            self.options.append(key)
            for v in vertices:
                self.at[v].append(b)
            return b
        for v in range(n):
            futures.append(option(("F",v),[v]))
            if mode == "past":
                for c in range(2,6):
                    passes.append(option(("P",v,c),[v]))
        ce = {frozenset(e) for e in self.edges}
        self.mates = [[] for _ in range(n)]
        for u,v in combinations(range(n),2):
            if frozenset((u,v)) in ce:
                continue
            b = option(("M",u,v),[u,v])
            self.mates[u].append(v)
            if self.side[u] != self.side[v]:
                joins.append(b)
        state = []
        for choices in self.at:
            state.append(choices[:])
            state.extend([[-x,-y] for x,y in combinations(choices,2)])
        if mode == "pair":
            assert len(joins) >= 2
            state.extend([[x for x in joins if x != j] for j in joins])
        else:
            state.append(passes if mode == "past" else futures)
        self.state = state
        self.B = len(self.options)-1
        self.path = HERE / (mode+"-"+"-".join(map(str,lengths))+".words")
        # Independent distance checker. Only the displayed additional matching
        # edge can introduce a new two-step path between two cycle edges.
        G = nx.Graph(self.edges)
        def norm(e): return tuple(sorted(e))
        def line_pairs(g):
            L = nx.line_graph(g)
            adj = {norm(e):{norm(f) for f in L[e]} for e in L}
            out = {}
            for e in adj:
                reach = set(adj[e])
                for f in adj[e]:
                    reach.update(adj[f])
                reach.discard(e)
                out[e] = reach
            return adj,out
        es = list(map(norm,self.edges))
        adj, near = line_pairs(G)
        self.adj = [(i,j) for i,j in combinations(range(n),2) if es[j] in adj[es[i]]]
        self.near = {(i,j) for i,j in combinations(range(n),2) if es[j] in near[es[i]]}
        self.audit_features = []
        for typ,v,*tail in self.options[1:]:
            if typ == "F":
                data = [i for i,e in enumerate(es) if v in e]
            elif typ == "P":
                H = G.copy()
                H.add_edges_from([(v,n),(n,n+1)])
                reach = line_pairs(H)[1][(n,n+1)]
                data = [i for i,e in enumerate(es) if e in reach]
            else:
                H = G.copy()
                H.add_edge(v,tail[0])
                reach = line_pairs(H)[1]
                data = [(i,j) for i,j in combinations(range(n),2)
                        if (i,j) not in self.near and es[j] in reach[es[i]]]
            self.audit_features.append((typ,tail,data))

    def count(self):
        target = 2 if self.mode == "pair" else 1
        @lru_cache(None)
        def dp(mask,t):
            if not mask: return int(t >= target)
            bit = mask & -mask
            v, rest = bit.bit_length()-1, mask ^ bit
            if self.mode == "past":
                ans = dp(rest,t) + 4*dp(rest,1)
            else:
                ans = dp(rest,1 if self.mode == "root" else t)
            for u in self.mates[v]:
                if rest >> u & 1:
                    a = self.mode == "pair" and self.side[v] != self.side[u]
                    ans += dp(rest^(1<<u),min(target,t+int(a)))
            return ans
        return dp((1<<self.n)-1,0)

    def coloring_solver(self):
        n,B = self.n,self.B
        X = lambda i,c: B + 5*i + c
        clauses = []
        for i in range(n):
            row = [X(i,c) for c in range(1,6)]
            clauses.append(row)
            clauses.extend([[-a,-b] for a,b in combinations(row,2)])
            p = self.prev[i]
            for c in range(1,6):
                clauses.append([-X(i,c),-X(p,c)])
                if c>=2:
                    clauses.append([-X(i,c),-X(self.prev[p],c)])
        for b,(typ,v,*tail) in enumerate(self.options[1:],1):
            inc = (v,self.prev[v])
            if typ == "F":
                clauses.append([-b,X(inc[0],1),X(inc[1],1)])
            elif typ == "P":
                clauses.extend([[-b,-X(i,tail[0])] for i in inc])
            else:
                u = tail[0]
                clauses.extend([[-b,-X(i,c),-X(j,c)] for i in inc
                                for j in (u,self.prev[u]) for c in range(2,6)])
        # Prefer a maximum ordinary matching on each cycle, but never use
        # failure under this preference as evidence of infeasibility.
        prefer = B+5*n+1
        top = prefer
        for cyc in self.cycles:
            enc = CardEnc.atleast([X(i,1) for i in cyc],len(cyc)//2,top_id=top)
            top = max(top,enc.nv)
            clauses.extend([[-prefer]+cl for cl in enc.clauses])
        return Solver(name="m22",bootstrap_with=clauses), prefer, X

    def blocker(self,w):
        assert len(w)==self.n and all(1<=x<=5 for x in w)
        S = [{w[v],w[p]}-{1} for v,p in enumerate(self.prev)]
        bad = []
        for b,(typ,v,*t) in enumerate(self.options[1:],1):
            conflict = ((len(S[v])>1) if typ=="F" else
                        (t[0] in S[v]) if typ=="P" else bool(S[v] & S[t[0]]))
            if conflict: bad.append(b)
        assert all(w[i]!=w[j] for i,j in self.adj)
        assert all(w[i]==1 or w[i]!=w[j] for i,j in self.near)
        independent = []
        for b,(typ,t,data) in enumerate(self.audit_features,1):
            if typ=="M":
                fail = any(w[i]==w[j]!=1 for i,j in data)
            elif typ=="P":
                fail = any(w[i]==t[0] for i in data)
            else:
                fail = sum(w[i]!=1 for i in data)>1
            if fail: independent.append(b)
        assert independent==bad, (w,independent,bad)
        return bad

def proofcheck(cnf):
    # Fresh nonincremental Glucose proof. Ignore deletions: every retained
    # premise was independently derived. MiniSat is used ONLY for BCP here.
    with Solver(name="g3",bootstrap_with=cnf,with_proof=True) as prover:
        assert not prover.solve()
        proof = prover.get_proof()
    adds = 0
    with Solver(name="m22",bootstrap_with=cnf) as up:
        for line in (proof or [])+["0"]:
            if line.startswith("d"): continue
            row = list(map(int,line.split()))
            assert row[-1]==0
            cl = row[:-1]
            ok,_ = up.propagate(assumptions=[-x for x in cl])
            assert not ok, ("not RUP",adds,cl)
            adds += 1
            if not cl: break
            up.add_clause(cl)
        else:
            raise AssertionError("no checked empty clause")
    return adds

def run(lengths,mode,seconds=40):
    start = monotonic()
    t = Case(lengths,mode)
    words = t.path.read_text().splitlines() if t.path.exists() else []
    blocks = [t.blocker(tuple(map(int,w))) for w in words]
    W,pref,X = t.coloring_solver()
    with W, Solver(name="m22",bootstrap_with=t.state+blocks) as A, t.path.open("a") as out:
        while A.solve():
            m = {x for x in A.get_model() if x>0}
            sel = sorted(x for x in m if x<=t.B)
            assert all(len(m.intersection(choices))==1 for choices in t.at)
            if not W.solve(assumptions=sel+[pref]) and not W.solve(assumptions=sel):
                print("SURVIVOR",lengths,mode,[t.options[b] for b in sel],flush=True)
                return "survivor"
            wm = set(W.get_model())
            w = tuple(next(c for c in range(1,6) if X(i,c) in wm) for i in range(t.n))
            cl = t.blocker(w)
            assert not (m & set(cl))
            A.add_clause(cl)
            blocks.append(cl)
            out.write("".join(map(str,w))+"\n")
            if monotonic()-start >= seconds:
                print("CHECKPOINT",lengths,mode,len(blocks),flush=True)
                return "partial"
    steps = proofcheck(t.state+blocks)
    print("CLOSED",lengths,mode,"states",t.count(),"words",len(blocks),
          "checked_RUP_steps",steps,"word_sha256",hashlib.sha256(t.path.read_bytes()).hexdigest(),
          "sec",round(monotonic()-start,2),flush=True)
    return "closed"
'''
(work/"experiment.py").write_text(src)
import sys
sys.path.insert(0,str(work))
from experiment import run
for n in range(3,9):
    run([n],"past",12)
for n in (4,6,8):
    run([n],"root",12)
for lengths in ([3,3],[3,5],[3,7],[5,5]):
    run(lengths,"pair",12)
```
