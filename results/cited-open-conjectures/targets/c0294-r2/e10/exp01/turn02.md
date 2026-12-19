```python
from pathlib import Path
from tempfile import mkdtemp

work = Path(mkdtemp(prefix="fivepartite-endpath-"))
lib = work / "experiment.py"
lib.write_text(r'''
from itertools import combinations
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

V = tuple(range(15))
def cls(i): return i//3
class Instance:
    def __init__(self, case):
        self.case = case
        self.I = (3,4) if case == "same" else (3,6)
        self.pool = IDPool()
        self.cnf = []
        self.edges = {}
        for a,b in combinations(V,2):
            if cls(a)!=cls(b):
                self.edges[a,b]=self.pool.id()
        for b in range(3,15):
            self.add([-self.arc(0,b) if b in self.I else self.arc(0,b)])
        low = []
        for u in V[1:]:
            lits=[self.arc(u,w) for w in V if cls(w)!=cls(u)]
            flag=self.pool.id()
            low.append(flag)
            for L in (lits,[-x for x in lits]):
                self.atmost(L,8)
                self.atmost(L,7,[flag])
        self.atmost(low,2)
    def arc(self,a,b):
        return self.edges[a,b] if a<b else -self.edges[b,a]
    def add(self,c): self.cnf.append(list(c))
    def atmost(self,L,k,guard=()):
        if k>=len(L): return
        f=CardEnc.atmost(L,bound=k,vpool=self.pool,encoding=EncType.seqcounter)
        self.cnf.extend([*guard,*c] for c in f.clauses)
    def cut(self,H,k,guard=()):
        # If all guard literals are false, exhibit a cut A -> B after < k deletions.
        A={i:self.pool.id() for i in H}
        B={i:self.pool.id() for i in H}
        T={i:self.pool.id() for i in H}
        for i in H:
            self.add([A[i],B[i],T[i]])
            self.add([-A[i],-B[i]])
        self.atmost(list(T.values()),k-1)
        self.add([*guard,*A.values()])
        self.add([*guard,*B.values()])
        for i in H:
            for j in H:
                if cls(i)!=cls(j):
                    self.add([-A[i],-B[j],self.arc(i,j)])
    def model(self,m):
        pos=set(x for x in m if x>0)
        return [{w for w in V if cls(w)!=cls(u) and
                 ((abs(self.arc(u,w)) in pos)==(self.arc(u,w)>0))} for u in V]

def cut_witness(G,H,k):
    for T in combinations(H,k-1):
        R=set(H)-set(T)
        for u in sorted(R):
            A={u}
            while True:
                N=A.union(*(G[i]&R for i in A))
                if N==A: break
                A=N
            if A!=R: return (T,sorted(R-A),sorted(A))
    return None

def hamcycle(G,H):
    from functools import lru_cache
    start=H[0]
    @lru_cache(None)
    def path(u,rest):
        if not rest: return (u,) if start in G[u] else ()
        for v in H:
            if rest>>v&1 and v in G[u]:
                p=path(v,rest^(1<<v))
                if p: return (u,)+p
        return ()
    return path(start,sum(1<<v for v in H[1:]))

def cases():
    for case in ("same","different"):
        F=Instance(case)
        Hs=[tuple(u for u in V if u not in (0,s)) for s in F.I]
        # If H_s has a Hamilton cycle, insert s -> 0. At least four
        # vertices of H_s enter s, and only three cannot follow 0.
        for H in Hs: F.cut(H,3)
        with Solver(name='cadical195',bootstrap_with=F.cnf) as S:
            ok=S.solve()
            print(case,'both 13-vertex graphs can fail 3-connectivity:',ok,flush=True)
            if ok:
                G=F.model(S.get_model())
                for s,H in zip(F.I,Hs):
                    C=hamcycle(G,H)
                    splice=[(x,y) for x,y in zip(C,C[1:]+C[:1]) if s in G[x] and y in G[0]]
                    print('s',s,'cut',cut_witness(G,H,3),'cycle length',len(C),'splice edges',splice,flush=True)
if __name__=="__main__": cases()
''')
print("library:", lib, flush=True)
exec(compile(lib.read_text(), str(lib), "exec"), {"__name__":"__main__"})
```
