```python
from itertools import combinations, permutations, product
from collections import Counter
from functools import lru_cache
from pysat.solvers import Solver
import time

# Simultaneously realize four independent private witnesses and the rooted
# hole. A hole vertex that is itself a witness can be duplicated as a true
# twin: P6 has no twin pair, so this never creates P6. Distinct leaf-private
# sets are anticomplete in the five surviving maximum-zero cases of turn 3.
E=tuple(combinations(range(4),2))
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b
def rel(b,p):
    return sum(((b>>E.index(tuple(sorted((p[u],p[v])))))&1)<<i for i,(u,v) in enumerate(E))
def paths(A,cap):
    out=[]
    def go(p,allowed):
        v=p[-1]
        if len(p)==6:
            if p[0]<v: out.append(p)
            return
        rest=allowed & ~(A[v]|(1<<v))
        for w in bits(A[v]&allowed):
            go(p+(w,),rest)
            if len(out)>=cap: return
    for v in range(len(A)):
        go((v,),((1<<len(A))-1)^(1<<v))
        if len(out)>=cap: break
    return out

class Search:
    def __init__(self,b,h,game):
        # 0..4=Q, 5..8=privates, 9..9+h-1=hole, then game obligations
        self.b,self.h=b,h
        root=9+h
        self.root=root
        self.fixed={}
        self.S=Solver(name="g4")
        self.extra=10000
        # The opening is (s,0,s). Include distinct replies for all three
        # switches (s,0,s)->(s,0,j), and also the possible (s,0,s)->(s,j,k)
        # switches when 0 is adjacent to k. Repeated actual robber vertices
        # can be represented by true twins. Each reply is exterior because
        # the destination contains the center.
        self.dests=[(0,j) for j in (1,2,3)]
        self.dests += [(j,k) for j,k in combinations((1,2,3),2)
                       if not b>>E.index((0,j))&1 or not b>>E.index((0,k))&1]
        self.n=root+(1+len(self.dests) if game else 0)
        def fix(u,v,val):
            key=self.var(u,v)
            self.fixed[key]=bool(val)
            self.S.add_clause([key if val else -key])
        for z,(u,v) in enumerate(E): fix(u,v,not b>>z&1)
        for i in range(4): fix(i,4,1)
        for j in range(4):
            for i in range(5): fix(i,5+j,i==j)
        for i,j in E: fix(5+i,5+j,0)
        for i in range(h):
            t=9+i
            fix(4,t,0); fix(0,t,0)
            for j in range(i):
                fix(9+j,t,i-j in (1,h-1))
        if game:
            fix(4,root,0);fix(0,root,0)
            for t,(i,j) in enumerate(self.dests,root+1):
                fix(4,t,0);fix(i,t,0);fix(j,t,0);fix(root,t,1)
        # Domination and private indicators, including the cloned witnesses.
        tail=list(range(5,self.n))
        for t in tail:
            self.S.add_clause([self.var(i,t) for i in range(5)])
        pr={}
        for t in tail:
            for i in range(4):
                self.extra+=1
                y=self.extra;pr[t,i]=y
                lits=[self.var(k,t)*(1 if k==i else -1) for k in range(5)]
                for l in lits:self.S.add_clause([-y,l])
                self.S.add_clause([y]+[-l for l in lits])
        for t,u in combinations(tail,2):
            for i in range(4):
                for j in range(4):
                    if i!=j:self.S.add_clause([-pr[t,i],-pr[u,j],-self.var(t,u)])
        # In a counterexample the winning robber for (s,0,s) and the hole
        # can be chosen in the same component of G-N[s,0]. Every contact j
        # nonadjacent to 0 that sees one endpoint of an edge there and misses
        # the other endpoint cannot miss a third vertex extending that P3.
        # Full induced-P6 exclusion below enforces this, without assuming
        # that any unspecified adjacency is present.
        self.learned=0
    @staticmethod
    def var(i,j):
        if i>j:i,j=j,i
        return 1+j*(j-1)//2+i
    def solve(self,rows):
        assumptions=[self.var(i+1,9+j)*(1 if m>>j&1 else -1)
                     for i,m in enumerate(rows) for j in range(self.h)]
        while self.S.solve(assumptions=assumptions):
            pos={v for v in self.S.get_model() if 0<v<10000}
            A=[0]*self.n
            for i,j in combinations(range(self.n),2):
                if self.var(i,j) in pos:A[i]|=1<<j;A[j]|=1<<i
            pp=paths(A,64)
            if not pp:return A
            for p in pp:
                cl=[]
                for x,y in combinations(range(6),2):
                    v=self.var(p[x],p[y])
                    if v not in self.fixed: cl.append(-v if y-x==1 else v)
                self.S.add_clause(cl)
                self.learned+=1
        return None

def rows_for(b,h):
    aut=[p for p in permutations(range(4)) if p[0]==0 and rel(b,p)==b]
    full=(1<<h)-1
    covers=[x for x in range(full+1) if not x or all(x&((1<<i)|(1<<((i+1)%h))) for i in range(h))]
    opts=[covers if b>>(j-1)&1 else range(full+1) for j in (1,2,3)]
    trs=[[sum(((x>>((a+d*t)%h))&1)<<t for t in range(h)) for x in range(full+1)]
         for a in range(h) for d in (1,-1)]
    seen=set()
    for r in product(*opts):
        if r in seen or r[0]|r[1]|r[2]!=full:continue
        for p in aut:
            for tr in trs:seen.add(tuple(tr[r[p[k]-1]] for k in (1,2,3)))
        # Maximum zero: adjacent hole vertices cannot be private to different leaves.
        masks=[sum(((m>>i)&1)<<j for j,m in enumerate(r,1)) for i in range(h)]
        if any(x!=y and x.bit_count()==y.bit_count()==1 for x,y in zip(masks,masks[1:]+masks[:1])):continue
        yield r

beg=time.monotonic()
print("b h | tested after cross-private edge condition | simultaneous witnesses | plus opening and simultaneous replies | path clauses learned",flush=True)
for h in (4,5,6):
    for b in (7,15,30,31,63):
        if time.monotonic()-beg>240:break
        W=Search(b,h,False); G=Search(b,h,True)
        n=w=g=0; ex=None; complete=True
        for r in rows_for(b,h):
            if time.monotonic()-beg>247:complete=False;break
            n+=1
            if W.solve(r) is None:continue
            w+=1
            A=G.solve(r)
            if A is not None:
                g+=1
                if ex is None:ex=(r,A)
        print(b,h,n,w,g,(W.learned,G.learned),"complete",complete,
              "first feasible core" if ex else "",ex or "",flush=True)
        W.S.delete();G.S.delete()
```
