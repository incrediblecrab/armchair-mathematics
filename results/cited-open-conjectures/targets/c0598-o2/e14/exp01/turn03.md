```python
from itertools import combinations, product
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

def bits(m):
    while m:
        h = m & -m
        yield h.bit_length() - 1
        m ^= h

def paths6(A, limit=96):
    def dfs(p, ban):
        a = p[-1]
        if len(p) == 6:
            if p[0] < a:
                yield p
        else:
            for b in bits(A[a] & ~ban):
                yield from dfs(p+(b,), ban | A[a] | (1 << b))
    count = 0
    for a in range(len(A)):
        for p in dfs((a,), 1 << a):
            yield p
            count += 1
            if count == limit:
                return

class Patch:
    def __init__(self, sig):
        self.s = Solver(name='g4')
        self.top = 1
        self.s.add_clause([1])
        self.cache = {}
        self.sig = sig
        L = list("vxir") + [t for t,k in zip("BJYU",sig) for _ in range(k)]
        self.L = L
        self.n = n = len(L)
        self.E = E = [[1]*n for _ in L]
        yes = {'vx','vY','xi','xJ','iB','BU','rB','rJ','rY','rU'}
        no = {'vi','vr','vB','vJ','vU','xr','xB','xU','ir','iU'}
        for a,b in combinations(range(n),2):
            pair = L[a]+L[b]
            E[a][b] = E[b][a] = 1 if pair in yes else -1 if pair in no else self.var()
        for a in range(n):
            self.cap([E[a][b] for b in range(n) if b!=a],11)
        for a in range(4,n-1):
            b=a+1
            if L[a]==L[b]:
                eq=1
                for j in range(n):
                    if j in (a,b) or E[a][j]==E[b][j]: continue
                    u,v=E[a][j],E[b][j]
                    self.add([-eq,u,-v])
                    eq=self.And((eq,-self.And((u,-v)),-self.And((-u,v))))
        for a,b,c in product(*(self.options(h) for h in (0,1,2))):
            D=tuple(sorted((a,b,c)))
            self.add([-E[0][a],-E[1][b],-E[2][c]]+
                     [self.And(-E[t][z] for z in D) for t in range(3,n)])
    def var(self):
        self.top+=1
        return self.top
    def add(self,ls):
        ls=set(ls)
        if 1 not in ls and not any(-x in ls for x in ls):
            self.s.add_clause(sorted(ls-{-1}))
    def And(self,ls):
        ls=frozenset(set(ls)-{1})
        if -1 in ls or any(-x in ls for x in ls): return -1
        if not ls: return 1
        if len(ls)==1: return next(iter(ls))
        if ls not in self.cache:
            q=self.var()
            for l in ls: self.add([-q,l])
            self.add([q]+[-l for l in ls])
            self.cache[ls]=q
        return self.cache[ls]
    def cap(self,ls,k):
        k-=ls.count(1)
        ls=[l for l in ls if abs(l)!=1]
        if k<0: self.add([])
        elif k==0:
            for l in ls: self.add([-l])
        elif len(ls)>k:
            f=CardEnc.atmost(ls,bound=k,top_id=self.top,encoding=EncType.seqcounter)
            self.top=f.nv
            self.s.append_formula(f.clauses)
    def options(self,c):
        return [t for t in range(self.n) if self.E[c][t]!=-1]
    def run(self,end):
        while monotonic()<end:
            self.s.conf_budget(1800)
            ok=self.s.solve_limited()
            if ok is None: continue
            if not ok: return 'U'
            M=set(self.s.get_model())
            A=[sum(1<<j for j,l in enumerate(row) if i!=j and l in M)
               for i,row in enumerate(self.E)]
            bad=list(paths6(A))
            if not bad: return 'S'
            for p in bad:
                self.add([(-1 if j==i+1 else 1)*self.E[p[i]][p[j]]
                          for i,j in combinations(range(6),2)])
        return '?'

ss=[(b,j,y,u) for b in range(2,10) for j in range(1,10)
    for y in range(1,10) for u in range(8) if b+j+y+u<=11]
assert len(ss)==330 and sum(sum(s)<11 for s in ss)==210
start=monotonic()
ans=[]
for sig in ss:
    if monotonic()-start>273:
        ans.append('?')
        continue
    P=Patch(sig)
    try: ans.append(P.run(min(start+274,monotonic()+1.4)))
    finally: P.s.delete()
print("Root-only projection: U=excluded even before extension, S=one-round feasible, ?=unresolved.")
print("Signature order is the list comprehension ss. Status string:",''.join(ans))
print("Counts by (degree,status):",sorted(Counter((sum(s),a) for s,a in zip(ss,ans)).items()))
print("Elapsed",round(monotonic()-start,2))
```
