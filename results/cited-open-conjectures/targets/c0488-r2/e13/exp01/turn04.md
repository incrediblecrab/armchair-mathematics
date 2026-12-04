```python
from math import comb
from functools import lru_cache
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

def ci(*ds):
    h=(1,)
    for d in ds:
        h=tuple(sum(h[max(0,i-d+1):i+1]) for i in range(len(h)+d-1))
    return h

@lru_cache(None)
def mac(i,n):
    if not n: return 0
    if not i: return 4
    a=0
    for j in range(i,0,-1):
        if not n: break
        k=j
        while comb(k+1,j)<=n: k+=1
        n-=comb(k,j); a+=comb(k+1,j+1)
    return a-int(i>=3)

def ref(h,C):
    return tuple(n-h[-1-i] for i,n in enumerate(C))

E=ci(3,4,4,4)
five=[(1,4,10,19,16,18,16)+tail+(0,0) for tail in
      [(10,6,1),(11,5,1),(11,6,0),(12,4,1),(12,5,0)]]
assert all(sum(h)==101 for h in five)

# Every quotient of a ternary polynomial ring with basepoint-free quartics
# and t independent quadrics has these length caps (t=0 uses the cubic).
# At t>=2 use either two coprime quadrics, or their common linear factor:
# the trace has length <=16 and its colon has at most 3-t variables.
def terncap(t):
    if t==0: return 48
    if t==1: return 32
    return max(16,16+4**(3-t)) if t<=3 else 16

# If a four-variable quotient contains an irreducible quadric and n>=4
# independent quadrics, it also contains LM by projective dimension.
# For trace on L and colon by L, write e for colon embedding dimension.
# The trace has t=n-(4-e) independent quadrics, at least one because of
# the irreducible quadric. For e<=2, its colon has length <=4**e.
# If both orders have e=3, each trace length <=17, and either colon
# is a quotient of the other trace. This works also for L=M.
cap=max([terncap(max(1,4-(4-e)))+4**e for e in range(3)]
        +[2*terncap(3)])
print("cap with irreducible quadric and >=4 quadrics:",cap,flush=True)

class Model:
    def __init__(self,degs):
        self.s=Solver(name="cadical195")
        self.pool=IDPool(start_from=2)
        self.s.add_clause([1])
        self.degs=degs; self.m=(1<<len(degs))-1
        self.C={v:ci(sum(d for i,d in enumerate(degs) if v>>i&1),3,4,4)
                for v in range(1,self.m+1)}
        self.P=[self.intervals(),self.intervals()]
        for v in range(1,self.m+1):
            for side in range(2):
                a=self.P[side][0,v]
                b=self.P[1-side][self.m^v,v]
                for r,t in zip(a,reversed(b)):
                    for x,y in zip(r,reversed(t)):
                        self.cl(-x,-y); self.cl(x,y)

    def cl(self,*ls):
        a=set(ls)-{-1}
        if 1 not in a and not any(-x in a for x in a):
            self.s.add_clause(list(a))

    def bit(self,p,i,k):
        if k<=0: return 1
        if not 0<=i<len(p) or k>len(p[i]): return -1
        return p[i][k-1]

    def grow(self,p):
        for i,row in enumerate(p[:-1]):
            for n in range(len(row)+1):
                self.cl(self.bit(p,i,n+1),-self.bit(p,i+1,mac(i,n)+1))

    def profile(self,C):
        p=tuple(tuple(self.pool.id() for _ in range(n)) for n in C)
        for row in p:
            for a,b in zip(row,row[1:]): self.cl(-b,a)
        self.grow(p)
        self.grow(tuple(tuple(-x for x in reversed(row)) for row in reversed(p)))
        return p

    def le(self,p,q):
        for i,row in enumerate(p):
            for k,x in enumerate(row,1): self.cl(-x,self.bit(q,i,k))

    def split(self,p,a,b,d):
        for i,row in enumerate(p):
            j=i-d
            for x in range(1+(len(a[i]) if i<len(a) else 0)):
                for y in range(1+(len(b[j]) if 0<=j<len(b) else 0)):
                    self.cl(-self.bit(a,i,x),-self.bit(b,j,y),self.bit(p,i,x+y))
                    self.cl(self.bit(a,i,x+1),self.bit(b,j,y+1),-self.bit(p,i,x+y+1))

    def intervals(self):
        m=self.m
        P={(u,v):self.profile(self.C[v])
           for u in range(m+1) for v in range(1,m+1) if not u&v}
        for (u,v),p in P.items():
            for w in range(1,v):
                if w&v!=w: continue
                self.split(p,P[u,w],P[u|w,v^w],
                           sum(d for i,d in enumerate(self.degs) if w>>i&1))
                self.le(P[u,w],p)
            for i in range(len(self.degs)):
                if u>>i&1: self.le(p,P[u^(1<<i),v])
        return P

    def conditional_cap(self,p,condition,bound):
        a=CardEnc.atmost([x for row in p for x in row],bound=bound,
                         vpool=self.pool,encoding=EncType.totalizer)
        for c in a.clauses: self.cl(-condition,*c)

    def solve5(self,label):
        p=self.P[0][0,self.m]; out=[]
        for i,h in enumerate(five):
            a=[v for j,n in enumerate(h) for v in
               (self.bit(p,j,n),-self.bit(p,j,n+1)) if v!=1]
            if self.s.solve(assumptions=a):
                out.append(i+1)
                if len(out)==1:
                    pos=set(x for x in self.s.get_model() if x>0)
                    print(label,"example",i+1,[(v,tuple(sum(x in pos for x in row)
                        for row in self.P[0][0,v])) for v in range(1,self.m)],flush=True)
        print(label,"surviving indices:",out,flush=True)

M=Model((2,2))
for P in M.P:
    for (u,v),p in P.items():
        if v in (1,2): M.conditional_cap(p,-M.bit(p,2,7),cap)
M.solve5("neither original factor splits")
M.s.delete()

M=Model((1,1,2))
M.solve5("one original factor splits, interval constraints")
# All single linear factors give ternary quotients. Conditional length
# bounds also apply to their residuals in (1,3,4,4).
for P in M.P:
    for (u,v),p in P.items():
        if v not in (1,2): continue
        for q in (p,tuple(tuple(-x for x in reversed(row)) for row in reversed(p))):
            for t in (1,2,3,4):
                M.conditional_cap(q,-M.bit(q,2,7-t),terncap(t))
M.solve5("one original factor splits, including ternary bounds")
M.s.delete()
```
