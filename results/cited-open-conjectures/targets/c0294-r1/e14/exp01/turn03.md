```python
from pathlib import Path
src = r'''
from itertools import combinations
from pysat.solvers import Solver
from pysat.formula import IDPool

class Test:
    def __init__(self,lens):
        self.lens=lens
        self.n=n=sum(lens)
        self.pool=IDPool()
        self.s=Solver(name="g4")
        self.add=self.s.add_clause
        self.cs=[]
        at=0
        for p in lens:
            self.cs.append(list(range(at,at+p)))
            at+=p
        self.nxt=[0]*n
        self.prv=[0]*n
        for C in self.cs:
            for i,j in zip(C,C[1:]+C[:1]):
                self.nxt[i]=j
                self.prv[j]=i
        self.arc=[[self.pool.id(('e',i,j)) if i!=j else 0 for j in range(n)] for i in range(n)]
        # Missing pairs form an equivalence relation. Allow arbitrarily many
        # classes: an UNSAT certificate also covers five classes of size k.
        self.miss=[[0]*n for _ in range(n)]
        for i,j in combinations(range(n),2):
            z=self.miss[i][j]=self.miss[j][i]=self.pool.id(('m',i,j))
            a,b=self.arc[i][j],self.arc[j][i]
            self.add([a,b,z])
            for t,u in combinations((a,b,z),2): self.add([-t,-u])
        for i,j,l in combinations(range(n),3):
            a,b,c=self.miss[i][j],self.miss[i][l],self.miss[j][l]
            for t,u,v in ((a,b,c),(b,c,a),(c,a,b)): self.add([-t,-u,v])
        for i in range(n): self.add([self.arc[i][self.nxt[i]]])
        for A,B in combinations(self.cs,2):
            for i in A:
                for j in B:
                    self.add([-self.arc[i][self.nxt[j]],-self.arc[j][self.nxt[i]]])
            # Three-cut exchange: detach a proper segment of one cycle as a
            # shorter cycle and splice the rest into the other cycle.
            for X,Y in ((A,B),(B,A)):
                t=min(len(X),len(Y))
                for start in range(len(X)):
                    for h in range(3,t):
                        first=X[start]
                        last=X[(start+h-1)%len(X)]
                        for y in Y:
                            self.add([-self.arc[last][first],-self.arc[self.prv[first]][self.nxt[y]],
                                      -self.arc[y][self.nxt[last]]])

    def witness(self,A,B,root=False):
        # A bad A->B arc i->j has i^+ and j^- in different classes.
        # The two-cut exclusion then forces i^+ -> j^-.
        terms=[]
        for i in A[:1] if root else A:
            for j in B[:1] if root else B:
                a=self.arc[i][j]
                b=self.arc[self.nxt[i]][self.prv[j]]
                z=self.pool.id(('bad',i,j))
                self.add([-z,a]); self.add([-z,b]); self.add([z,-a,-b])
                terms.append(z)
        return terms

    def pair(self,neutral=False):
        A,B=self.cs
        if neutral:
            for X,Y in ((A,B),(B,A)):
                for z in self.witness(X,Y): self.add([-z])
        else:
            self.add(self.witness(A,B,True))
            self.add(self.witness(B,A))

    def solve_local(self):
        if not self.s.solve(): return None
        M=set(self.s.get_model())
        return [[a in M for a in row] for row in self.arc]

if __name__=="__main__":
    for p,q in ((3,3),(3,4),(3,12),(4,7),(6,9),(10,10),(3,27),(10,30),(20,20)):
        for neutral in (False,True):
            t=Test([p,q])
            t.pair(neutral)
            # This first pass tests only two- and three-cut restrictions, not
            # the full minimal-factor condition. SAT here is not a counterexample.
            t.s.conf_budget(30000)
            res=t.s.solve_limited()
            print((p,q),"neutral" if neutral else "both bad",res,t.s.accum_stats(),flush=True)
            t.s.delete()
'''
Path("balance_factor_probe.py").write_text(src)
exec(compile(src,"balance_factor_probe.py","exec"))
```
