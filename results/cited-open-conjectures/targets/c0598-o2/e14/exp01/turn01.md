```python
from pathlib import Path
src = r'''
from itertools import combinations, product
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

T = 1
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def paths6(A, limit=None):
    seen = set()
    def dfs(p, ban):
        if len(p) == 6:
            if p[0] < p[-1]:
                key = tuple(sorted(p))
                if key not in seen:
                    seen.add(key)
                    yield p
            return
        a = p[-1]
        for b in bits(A[a] & ~ban):
            yield from dfs(p+(b,), ban | A[a] | (1 << b))
    for a in range(len(A)):
        for p in dfs((a,), 1 << a):
            yield p
            if limit is not None and len(seen) >= limit:
                return

class Formula:
    def __init__(self):
        self.s = Solver(name='g4')
        self.top = T
        self.s.add_clause([T])
        self.ands = {}
    def var(self):
        self.top += 1
        return self.top
    def add(self, ls):
        ls = set(ls)
        if T in ls or any(-x in ls for x in ls):
            return
        self.s.add_clause(sorted(ls-{-T}))
    def And(self, ls):
        ls = frozenset(set(ls)-{T})
        if -T in ls or any(-x in ls for x in ls): return -T
        if not ls: return T
        if len(ls)==1: return next(iter(ls))
        if ls not in self.ands:
            q = self.var()
            for l in ls: self.add([-q,l])
            self.add([q]+[-l for l in ls])
            self.ands[ls] = q
        return self.ands[ls]
    def atmost(self, ls, k):
        ls = list(ls)
        k -= ls.count(T)
        ls = [l for l in ls if abs(l)!=T]
        if k<0: self.add([])
        elif k==0:
            for l in ls: self.add([-l])
        elif len(ls)>k:
            f = CardEnc.atmost(ls, bound=k, top_id=self.top, encoding=EncType.seqcounter)
            self.top = f.nv
            self.s.append_formula(f.clauses)
    def lexge(self, left, right):
        eq = T
        for a,b in zip(left,right):
            if a==b: continue
            self.add([-eq,a,-b])
            eq = self.And([eq,-self.And([a,-b]),-self.And([-a,b])])
            if eq == -T: break
    def solve(self, deadline):
        while monotonic()<deadline:
            self.s.conf_budget(3000)
            ans = self.s.solve_limited()
            if ans is not None: return ans
        return None

class Patch(Formula):
    def __init__(self,sig,d=11):
        super().__init__()
        self.sig,self.d = sig,d
        labels = list("vxir") + [t for t,k in zip("BJYU",sig) for _ in range(k)]
        self.lab = labels
        self.n = n = len(labels)
        self.E = [[T]*n for _ in labels]
        yes = {'vx','vY','xi','xJ','iB','BU','rB','rJ','rY','rU'}
        no = {'vi','vr','vB','vJ','vU','xr','xB','xU','ir','iU'}
        for a,b in combinations(range(n),2):
            pair = labels[a]+labels[b]
            val = T if pair in yes else -T if pair in no else self.var()
            self.E[a][b] = self.E[b][a] = val
        for a in range(n):
            self.atmost((self.E[a][b] for b in range(n) if b!=a),d)
        for a in range(4,n-1):
            b=a+1
            if labels[a]==labels[b]:
                I=[j for j in range(n) if j not in (a,b)]
                self.lexge([self.E[a][j] for j in I],[self.E[b][j] for j in I])
        self.pathcuts = 0
    def options(self,c):
        return [t for t in range(self.n) if self.E[c][t]!=-T]
    def safe(self,t,D):
        return self.And(-self.E[t][a] for a in D)
    def root(self):
        E=self.E
        for a,b,c in product(*(self.options(h) for h in (0,1,2))):
            D=tuple(sorted((a,b,c)))
            self.add([-E[0][a],-E[1][b],-E[2][c]]+
                     [self.safe(t,D) for t in range(3,self.n)])
    def masks(self):
        mdl=self.s.get_model()
        pos={x for x in mdl if x>0}
        def true(l): return l in pos if l>0 else -l not in pos
        return [sum(1<<b for b,l in enumerate(row) if b!=a and true(l))
                for a,row in enumerate(self.E)]
    def cutpath(self,p):
        E=self.E
        self.add([(-1 if j==i+1 else 1)*E[p[i]][p[j]]
                  for i,j in combinations(range(6),2)])
        self.pathcuts+=1
    def cleanmodel(self,end):
        while True:
            ok=self.solve(end)
            if ok is not True: return ok,None
            A=self.masks()
            bad=list(paths6(A,80))
            if not bad: return True,A
            for p in bad: self.cutpath(p)

def signatures(d=11):
    return [(b,j,y,u) for b in range(2,d) for j in range(1,d)
            for y in range(1,d) for u in range(d+1)
            if b+j+y+u<=d]
'''
Path("d11_patch.py").write_text(src)
from d11_patch import *
import json
from collections import Counter
ss=signatures()
assert len(ss)==330 and sum(sum(s)<11 for s in ss)==210
records=[]
start=monotonic()
for idx,sig in enumerate(ss):
    p=Patch(sig)
    p.root()
    ok,A=p.cleanmodel(min(start+276,monotonic()+1.2))
    records.append((sig,ok,A))
    p.s.delete()
    if monotonic()>start+276: break
Path("d11_root.json").write_text(json.dumps(records))
print("one-round patch test: signature count by (deg(r), SAT/UNSAT/unknown)")
print(sorted(Counter((sum(s),str(ok)) for s,ok,_ in records).items()))
print("tested",len(records),"of",len(ss),"elapsed",round(monotonic()-start,2))
print("SAT signatures:",[s for s,ok,_ in records if ok])
print("unresolved:",[s for s,ok,_ in records if ok is None]+ss[len(records):])
```
