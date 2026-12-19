```python
from itertools import combinations, permutations
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

V = tuple(range(15))
ALL = (1 << 15) - 1
def cl(a): return a // 3
def mask(H): return sum(1 << x for x in H)

class Search:
    def __init__(self, case):
        self.I = (3, 4) if case == "same" else (3, 6)
        self.pool = IDPool()
        self.cnf = []
        self.edges = {(a,b): self.pool.id() for a,b in combinations(V,2) if cl(a)!=cl(b)}
        self.cutvars = {}
        self.degreevars = {}
        self.rules = set()
        for u in range(3,15):
            self.cnf.append([self.arc(u,0) if u in self.I else self.arc(0,u)])
        flags = []
        for u in V[1:]:
            f = self.pool.id()
            flags.append(f)
            out = [self.arc(u,w) for w in V if cl(w)!=cl(u)]
            for L in (out, [-x for x in out]):
                self.am(L,8)
                self.am(L,7,[f])
        self.am(flags,2)
        for s in self.I:
            self.rule((s,0))
            for a in V[1:]:
                if cl(a)!=cl(s):
                    self.rule((a,s,0))
    def arc(self,a,b):
        return self.edges[a,b] if a<b else -self.edges[b,a]
    def am(self,L,b,guard=()):
        if b >= len(L): return
        if b < 0:
            self.cnf.append(list(guard))
            return
        self.cnf.extend([*guard,*c] for c in CardEnc.atmost(
            lits=L,bound=b,vpool=self.pool,encoding=EncType.seqcounter).clauses)
    def cut(self,H):
        if H in self.cutvars: return self.cutvars[H]
        k = max(sum(cl(x)==i for x in H) for i in range(5))
        z = self.pool.id()
        self.cutvars[H] = z
        A = {x:self.pool.id() for x in H}
        B = {x:self.pool.id() for x in H}
        T = {x:self.pool.id() for x in H}
        for x in H:
            self.cnf.extend([[A[x],B[x],T[x]],[-A[x],-B[x]],
                             [-A[x],-T[x]],[-B[x],-T[x]]])
        self.am(list(T.values()),k-1)
        self.cnf.extend([[-z,*A.values()],[-z,*B.values()]])
        for x in H:
            for y in H:
                if cl(x)!=cl(y):
                    self.cnf.append([-A[x],-B[y],self.arc(x,y)])
        return z
    def rule(self,P):
        # A Hamilton cycle of H has |H| successor pairs. If more vertices
        # enter P[0] than cannot follow 0, at least one pair admits P.
        if P in self.rules: return
        self.rules.add(P)
        H = tuple(x for x in V if x not in P)
        z = self.cut(H)
        a = P[0]
        bad = sum(cl(u)==0 or u in self.I for u in H)
        g = [-self.arc(x,y) for x,y in zip(P[:-2],P[1:-1])]
        # The last arc s -> 0 is fixed. Each nonfirst vertex on P is
        # a potential lost inneighbor of a, except its successor.
        lost = sum(cl(u)!=cl(a) and u!=P[1] and
                   not (u==0 and a in self.I) for u in P[1:])
        if 4-lost > bad:
            self.cnf.append([*g,z])
        else:
            key = (H,a)
            if key not in self.degreevars:
                d = self.pool.id()
                self.degreevars[key]=d
                self.am([self.arc(u,a) for u in H if cl(u)!=cl(a)],bad,[-d])
            self.cnf.append([*g,z,self.degreevars[key]])
    def graph(self,model):
        pos = set(x for x in model if x>0)
        G = [0]*15
        R = [0]*15
        for (u,v),e in self.edges.items():
            a,b = (u,v) if e in pos else (v,u)
            G[a] |= 1<<b
            R[b] |= 1<<a
        assert R[0]==mask(self.I)
        ms=[min(x.bit_count(),y.bit_count()) for x,y in zip(G,R)]
        assert ms[0]==2 and min(ms[1:])>=4 and ms[1:].count(4)<=2
        return G,R
    def strong(self,G,R,H):
        k=max(sum(cl(x)==i for x in H) for i in range(5))
        m=mask(H)
        for t in combinations(H,k-1):
            h=m^mask(t)
            for adj in (G,R):
                seen=q=h&-h
                while q and seen!=h:
                    bit=q&-q
                    q ^= bit
                    new=adj[bit.bit_length()-1]&h&~seen
                    seen |= new
                    q |= new
                if seen!=h: return False
        return True
    def more(self,G,R):
        # Prefer shorter insertions. For a successful vertex set, add
        # all orders with the same last two vertices, not only this model's.
        found={}
        for n in (2,3,4):
            opts = []
            for s in self.I:
                for Q in combinations([u for u in V[1:] if u!=s],n):
                    Pset=(0,s,*Q)
                    H=tuple(x for x in V if x not in Pset)
                    h=mask(H)
                    bad=(h&~G[0]).bit_count()
                    for q in permutations(Q):
                        if (R[q[0]]&h).bit_count()<=bad: continue
                        P=(*q,s,0)
                        if all(G[x]>>y&1 for x,y in zip(P,P[1:])):
                            opts.append((-(R[q[0]]&h).bit_count(),H,s,Q))
                            break
            for _,H,s,Q in sorted(opts):
                if H not in found:
                    found[H]=self.strong(G,R,H)
                if found[H]:
                    yield H,s,Q
            if any(found.values()): return

def run(case,seconds):
    start=monotonic()
    f=Search(case)
    with Solver(name="cadical195",bootstrap_with=f.cnf) as S:
        models=0
        while monotonic()-start<seconds:
            S.conf_budget(6000)
            ok=S.solve_limited()
            if ok is None: continue
            if not ok:
                print(case,"UNSAT (discovery run; proof replay still required)",flush=True)
                break
            models+=1
            G,R=f.graph(S.get_model())
            old=len(f.cnf)
            chosen=set()
            for H,s,Q in f.more(G,R):
                if H in chosen: continue
                chosen.add(H)
                for q in permutations(Q):
                    P=(*q,s,0)
                    if all(cl(x)!=cl(y) for x,y in zip(P,P[1:])):
                        f.rule(P)
                if len(chosen)==5: break
            if not chosen:
                print(case,"uncovered orientation, outgoing masks:",G,flush=True)
                break
            S.append_formula(f.cnf[old:])
            if models in (1,10,50,100):
                print(case,"models",models,"cuts",len(f.cutvars),
                      "clauses",len(f.cnf),"elapsed",round(monotonic()-start,1),flush=True)
        else:
            print(case,"time budget, not UNSAT",flush=True)
        print(case,"models",models,"rules",len(f.rules),"cut sets",len(f.cutvars),
              "conflicts",S.accum_stats()["conflicts"],flush=True)

for case in ("same","different"):
    run(case,110)
```
