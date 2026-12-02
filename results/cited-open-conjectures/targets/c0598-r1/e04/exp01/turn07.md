```python
import itertools as it
import time
from collections import Counter
from pysat.solvers import Solver

# Use the closed masks from runs 3 and 4 as lemmas inside the same search.
# If (K,r) wins, EVERY y seeing r and exactly one endpoint of K can serve
# as z (reverse K if needed). The four winning exits avoiding y must
# therefore induce K4 or K4 minus one consecutive exit pair.
OPEN = {31, 55, 62, 63}
pairs = list(it.combinations(range(4), 2))
assert {63 ^ (1 << pairs.index((i, i+1))) for i in range(3)} | {63} == OPEN

def bits(x):
    while x:
        a = x & -x
        yield a.bit_length()-1
        x ^= a

class Search:
    def __init__(self, m):
        self.m = m
        self.s = Solver(name='cadical195')
        self.fixed = {}
        self.clauses = set()
        self.n = 0
        self.centers = []
        self.ncuts = self.models = 0
        self.grow(10)
        for i,j in it.combinations(range(10), 2):
            edge = (j == i+1 and i < 5) or (i == 5 and j >= 6) or j == 6+i
            if i >= 6:
                edge = bool(m & (1 << pairs.index((i-6,j-6))))
            self.fix(i,j,edge)
        self.centers = [6, 9]  # 4 already has its four winning exits
        self.types = [None]*4 + [3, None, 0,1,2,3]

    @staticmethod
    def var(i,j):
        if i>j: i,j=j,i
        assert i<j
        return 1 + j*(j-1)//2 + i

    def grow(self,n):
        self.n=n

    def fix(self,i,j,v):
        k=self.var(i,j)
        if k in self.fixed:
            assert self.fixed[k] == bool(v)
        else:
            self.fixed[k]=bool(v)
            self.s.add_clause([k if v else -k])

    def expand(self,y):
        # Distinct fresh representatives are WLOG: blow up every vertex to
        # a sufficiently large clique of true twins. P7 cannot contain two
        # true twins, and projecting cops lifts the original evasion strategy.
        st=self.n
        self.grow(st+4)
        for i in range(4):
            w=st+i
            for c in range(4): self.fix(c,w,c==i)
            self.fix(5,w,True)
            self.fix(y,w,False)
        consecutive = []
        for i,j in pairs:
            if j-i>1: self.fix(st+i,st+j,True)
            else: consecutive.append(self.var(st+i,st+j))
        for a,b in it.combinations(consecutive,2):
            self.s.add_clause([a,b])
        self.types.extend(range(4))
        self.centers.extend([st,st+3])

    def solve(self,deadline):
        local = Counter()
        while time.monotonic()<deadline:
            if not self.s.solve():
                return 'UNSAT',dict(local)
            self.models+=1
            model={v for v in self.s.get_model() if v>0}
            n=self.n; full=(1<<n)-1
            g=[0]*n
            for i,j in it.combinations(range(n),2):
                if self.var(i,j) in model:
                    g[i]|=1<<j;g[j]|=1<<i
            cuts=set()
            def walk(p,free):
                last=p[-1]
                if len(p)==7:
                    if p[0]>last:return
                    # Omit globally fixed pairs. All completions falsifying
                    # the resulting clause contain this same induced path.
                    c=[]
                    for a,b in it.combinations(range(7),2):
                        v=self.var(p[a],p[b])
                        if v not in self.fixed:
                            c.append(-v if b==a+1 else v)
                    cuts.add(tuple(sorted(c)))
                    return
                for w in bits(free&g[last]):
                    walk(p+(w,),free&~g[last])
                    if len(cuts)>=4000:return
            for v in range(n):
                walk((v,),full^(1<<v))
                if len(cuts)>=4000:break
            if not cuts:
                self.last=g
                return 'P7-free relaxation',dict(local)
            # Every returned clause is falsified by this model.
            assert cuts.isdisjoint(self.clauses)
            for c in sorted(cuts,key=len):
                self.s.add_clause(c)
                local[len(c)]+=1
            self.clauses.update(cuts)
            self.ncuts+=len(cuts)
        return 'budget',dict(local)

start=time.monotonic()
for m in [31,55,62,63]:
    s=Search(m)
    deadline=time.monotonic()+58
    out='not started'
    for k in range(12):
        if k:
            y=s.centers.pop(0)
            s.expand(y)
        out,hist=s.solve(deadline)
        print('mask',m,'additional bridges',k,'order',s.n,'result',out,
              'models',s.models,'total P7 cuts',s.ncuts,'latest clause lengths',hist,
              flush=True)
        if out!='P7-free relaxation':break
    print('seed',m,'CLOSED by necessary bridge obligations' if out=='UNSAT'
          else 'UNRESOLVED; no robber certificate',flush=True)
    s.s.delete()
print('seconds',round(time.monotonic()-start,2))
```
