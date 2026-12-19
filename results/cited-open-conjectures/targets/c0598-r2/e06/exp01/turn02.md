```python
from pathlib import Path
from itertools import combinations
from collections import Counter
import networkx as nx

work, = Path(".").glob("p6_deg9_*/core.py")
work = work.parent
exec((work / "core.py").read_text())

# Size 8 is the new single-entrance type permitted by raising the cap.
# Generate R and that entrance together: x sees eight vertices T,
# misses five vertices D, and has the pendant neighbor g on this subboard.
src = r'''
from itertools import combinations, permutations
from threading import Timer
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

class Board:
    def __init__(self, n, robber, fixed):
        self.n = n
        self.robber = tuple(robber)
        self.pool = IDPool()
        self.s = Solver(name="cadical195")
        self.true = self.var(("constant",))
        self.s.add_clause([self.true])
        self.fixed = dict(fixed)
        self.edge = {}
        for i,j in combinations(range(n),2):
            self.edge[i,j] = (self.true if fixed[i,j] else -self.true) if (i,j) in fixed else self.var(("edge",i,j))

    def var(self,k):
        return self.pool.id(k)

    def e(self,i,j):
        return self.edge[min(i,j),max(i,j)]

    def clause(self,*ls):
        if self.true in ls: return
        ls = set(ls)-{-self.true}
        if not any(-a in ls for a in ls):
            self.s.add_clause(list(ls))

    def cap(self,ls,k):
        k -= ls.count(self.true)
        vs = [v for v in ls if abs(v)!=self.true]
        if k<0: self.clause()
        elif len(vs)>k:
            self.s.append_formula(CardEnc.atmost(vs,k,vpool=self.pool,encoding=EncType.seqcounter).clauses)

    def interchange(self,i,j):
        # Necessary for the lexicographically largest upper-triangle labelling.
        prefix = self.true
        for k in range(self.n):
            if k in (i,j): continue
            a,b = self.e(i,k),self.e(j,k)
            if a==b: continue
            self.clause(-prefix,a,-b)
            nxt = self.var(("prefix",i,j,k))
            self.clause(-prefix,-a,-b,nxt)
            self.clause(-prefix,a,b,nxt)
            prefix = nxt

    def evasion(self):
        # E is a post-robber, pre-cop invariant. Split a simultaneous
        # cop move into two universal choices with NO intervening reply.
        V=range(self.n); R=self.robber
        def P(tag,i,j,r):
            return self.var((tag,min(i,j),max(i,j),r))
        for i in V:
            for j in range(i,self.n):
                self.clause(*(P("E",i,j,r) for r in R))
                for r in R:
                    E=P("E",i,j,r); B=P("B",i,j,r)
                    if r==i or r==j:
                        self.clause(-E); self.clause(-B)
                        continue
                    self.clause(-E,-self.e(i,r))
                    self.clause(-E,-self.e(j,r))
                    opts=[P("E",i,j,r)]
                    for t in R:
                        if t in (i,j,r): continue
                        rt=self.e(r,t)
                        if rt==-self.true: continue
                        Et=P("E",i,j,t)
                        if rt==self.true: opts.append(Et); continue
                        w=self.var(("reply",i,j,r,t))
                        self.clause(-w,rt); self.clause(-w,Et)
                        opts.append(w)
                    self.clause(-B,*opts)
        for i in V:
            for j in V:
                for r in R:
                    M=self.var(("half",i,j,r))
                    # M: first cop already at i, second still at j.
                    for k in V:
                        move=self.true if k==i else self.e(i,k)
                        self.clause(-P("E",k,j,r),-move,M)
                        move=self.true if k==j else self.e(j,k)
                        self.clause(-M,-move,P("B",i,k,r))

    def solve(self,seconds):
        # Conflict-limited slices also work with CaDiCaL builds that
        # do not implement asynchronous interrupts.
        import time
        stop=time.monotonic()+seconds
        while time.monotonic()<stop:
            self.s.conf_budget(1800)
            ans=self.s.solve_limited()
            if ans is not None: return ans
        return None

    def graph(self):
        m=set(self.s.get_model())
        return tuple(sum(1<<j for j in range(self.n) if i!=j and self.e(i,j) in m) for i in range(self.n))

def pathcuts(B,A,pendant=None):
    # Enumerate actual witnesses only. With pendant=x add the known
    # edge gx; any induced P5 starting at x is already forbidden.
    n=len(A); cuts=set()
    def dfs(p,available):
        if len(p)==6 or (len(p)==5 and p[0]==pendant):
            P=set(zip(p,p[1:])) | set(zip(p[1:],p))
            clause=tuple(sorted({(-1 if (i,j) in P else 1)*B.e(i,j)
                                 for i,j in combinations(p,2)}-{-B.true}))
            cuts.add(clause)
            return
        v=p[-1]
        for j in bits(A[v]&available):
            dfs(p+(j,),available&~A[v])
    for i in range(n): dfs((i,),((1<<n)-1) ^ (1<<i))
    for c in cuts: B.clause(*c)
    return len(cuts)

def size8_board(D,H):
    n=len(D); assert n==5
    R=range(13); T=range(n,13); x=13
    fixed={(i,j):bool(D[i]>>j&1) for i,j in combinations(range(n),2)}
    fixed.update({(i,x):i>=n for i in R})
    b=Board(14,R,fixed)
    for i in R:
        b.cap([b.e(i,j) for j in R if i!=j],8)
    for i,j in combinations(T,2): b.interchange(i,j)
    # Each T vertex must be harmless by itself with cops fixed at g,x.
    # It also cannot create the induced prefix g-x-y-a-b-c.
    allowed=[]
    for mask in range(1<<n):
        A=add(add(add(D,0),1<<n), mask | (1<<(n+1)))
        if not has_p6(A) and not one_mobile_wins(A,H):
            allowed.append(mask)
    for y in T:
        for mask in set(range(1<<n))-set(allowed):
            b.clause(*[(-1 if mask>>i&1 else 1)*b.e(i,y) for i in range(n)])
    for C in comps(D):
        b.clause(*(b.e(i,j) for i in bits(C) for j in T))
    b.evasion()
    return b,allowed
'''
(work / "satboard.py").write_text(src)
exec(src)

import json, time
tests = []
for S in nx.graph_atlas_g():
    if len(S)!=5: continue
    D=tuple(sum(1<<w for w in S[i]) for i in range(5))
    hard=[C for C in comps(D) if not one_mobile_wins(D,C)]
    if hard: tests.append((D,hard[0]))
saved=[]
for i,(D,H) in enumerate(tests):
    b,allowed=size8_board(D,H)
    start=time.monotonic(); cuts=0
    while True:
        t=20-(time.monotonic()-start)
        if t<=0: ans=None; break
        ans=b.solve(t)
        if ans is not True: break
        A=b.graph()
        new=pathcuts(b,A,13)
        if new: cuts+=new; continue
        U=tuple(z&8191 for z in A[:13])
        parts=list(comps(U))
        if len(parts)>1:
            C=parts[0]
            b.clause(*(b.e(j,k) for j in bits(C) for k in bits(8191^C)))
            continue
        assert not has_p6(add(A,1<<13))
        saved.append(dict(D=D,R=U,type=A[13]))
        break
    print(i,"D",D,"allowed wing masks",len(allowed),"SAT" if ans is True else "UNSAT" if ans is False else "budget",
          "path cuts",cuts,"seconds",round(time.monotonic()-start,1),flush=True)
    b.s.delete()
(work / "size8_first.json").write_text(json.dumps(saved))
print("Explicit resistant single-entrance boards:",saved)
```
