```python
from itertools import combinations
from functools import reduce
from math import gcd
from collections import Counter
from time import monotonic
import numpy as np
from pysat.solvers import Solver

t0 = monotonic()
reps = [(0,1,2,3),(0,1,2,4),(0,1,3,4),(0,1,4,6),(0,2,4,5),(1,2,3,4)]
edges = [(0,2),(1,3),(2,3),(3,4),(4,5),(5,6),(6,7)]
adj = [[v for u,v in edges if u==i]+[u for u,v in edges if v==i] for i in range(8)]
todo = [tuple(int(i==j) for i in range(8)) for j in range(8)]
roots = set(todo)
while todo:
    a = todo.pop()
    for i in range(8):
        b=list(a)
        b[i]=sum(a[j] for j in adj[i])-a[i]
        b=tuple(b)
        if b not in roots:
            roots.add(b)
            todo.append(b)
assert len(roots)==240

def prim(v):
    v=tuple(map(int,v))
    g=reduce(gcd,v,0)
    if not g: return ()
    if next(x for x in v if x)<0: g=-g
    return tuple(x//g for x in v)

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def host(J):
    F=sorted({prim(a[i] for i in range(8) if i not in J) for a in roots}-{()})
    A=np.array(F,dtype=np.int64)
    ij=np.array(list(combinations(range(len(F)),2)))
    a,b=A[ij].transpose(1,0,2)
    wedge=np.array([a[:,i]*b[:,j]-a[:,j]*b[:,i] for i,j in combinations(range(4),2)]).T
    lines={}
    for (i,j),v in zip(ij.tolist(),wedge):
        k=prim(v)
        lines[k]=lines.get(k,0)|(1<<i)|(1<<j)
    ijk=np.array(list(combinations(range(len(F)),3)))
    a,b,c=A[ijk].transpose(1,0,2)
    def det(i,j,k):
        return (a[:,i]*(b[:,j]*c[:,k]-b[:,k]*c[:,j])-
                a[:,j]*(b[:,i]*c[:,k]-b[:,k]*c[:,i])+
                a[:,k]*(b[:,i]*c[:,j]-b[:,j]*c[:,i]))
    ker=np.array([(-1)**l*det(*(j for j in range(4) if j!=l)) for l in range(4)]).T
    rays=sorted({prim(v) for v in ker}-{()})
    planes=[sum(1<<int(i) for i in np.flatnonzero(A@v==0)) for v in rays]
    return F,sorted(lines.values()),sorted(planes)

class Formula:
    def __init__(self):
        self.top=0
        self.s=Solver(name="g4")
        self.add=self.s.add_clause
    def var(self):
        self.top+=1
        return self.top
    def atmost1(self,row):
        for a,b in combinations(row,2): self.add([-a,-b])
    def any(self,row):
        if len(row)==1: return row[0]
        u=self.var()
        self.add([-u]+row)
        for a in row: self.add([-a,u])
        return u
    def multi(self,row):
        v=self.var()
        for a,b in combinations(row,2): self.add([-a,-b,v])
        for i in range(len(row)): self.add([-v]+row[:i]+row[i+1:])
        if not row: self.add([-v])
        return v

def quotient_formula(groups,qlines):
    # A group is a parallel class modulo the fixed singleton p. Independence
    # makes it monochromatic, and forbids three colors on a quotient line.
    # A same-color pair in DISTINCT groups needs an owner on its lifted line.
    # That owner is not p and projects to a third group. Conversely an unsafe
    # non-p element needs two same-color witnesses in DISTINCT other groups:
    # a line containing p cannot witness unsafety of any element other than p.
    f=Formula()
    n=len(groups)
    y=[[f.var() for _ in range(3)] for _ in groups]
    for row in y: f.atmost1(row)
    for c in range(3):
        f.add([row[c] for row in y])
        if c:
            for i in range(n): f.add([-y[i][c]]+[y[j][c-1] for j in range(i)])
    bad=[[[] for _ in range(3)] for _ in groups]
    for L in qlines:
        if len(L)==2:
            for c in range(3): f.add([-y[L[0]][c],-y[L[1]][c]])
            continue
        rows=[[y[i][c] for i in L] for c in range(3)]
        u=[f.any(row) for row in rows]
        v=[f.multi(row) for row in rows]
        f.add([-a for a in u])
        for c in range(3):
            f.add([-v[c]]+[u[d] for d in range(3) if d!=c])
            for i in L: bad[i][c].extend(v[d] for d in range(3) if d!=c)
    for i,row in enumerate(y):
        for c,a in enumerate(row): f.add([-a]+bad[i][c])
    return f,y

def add_lift(f,y,p,F,lines,planes,groups):
    x=[[f.var() for _ in range(3)] if i!=p else [] for i in range(len(F))]
    for i,G in enumerate(groups):
        for c in range(3):
            row=[x[j][c] for j in G]
            f.add([-y[i][c]]+row)
            for a in row: f.add([-a,y[i][c]])
    # p itself must also be unsafe.
    f.add([f.multi([x[i][c] for i in G]) for G in groups if len(G)>=2 for c in range(3)])
    bad=[[[] for _ in range(3)] for _ in F]
    for m in lines:
        if m>>p&1: continue
        L=list(bits(m))
        if len(L)==2:
            for c in range(3): f.add([-x[L[0]][c],-x[L[1]][c]])
            continue
        rows=[[x[i][c] for i in L] for c in range(3)]
        u=[f.any(row) for row in rows]
        v=[f.multi(row) for row in rows]
        f.atmost1(v)
        f.add([-a for a in u])
        for c in range(3):
            f.add([-v[c]]+[u[d] for d in range(3) if d!=c])
            for i in L: bad[i][c].extend(v[d] for d in range(3) if d!=c)
    for i,row in enumerate(x):
        for c,a in enumerate(row): f.add([-a]+bad[i][c])
    return x

def exact_lift(f,x,p,F,lines,planes,deadline):
    while monotonic()<deadline:
        f.s.conf_budget(18000)
        ans=f.s.solve_limited()
        if ans is not True: return ("UNSAT" if ans is False else "UNKNOWN"),None
        model=set(f.s.get_model())
        B=[1<<p]+[sum(1<<i for i,row in enumerate(x) if row and row[c] in model) for c in range(3)]
        cuts=0
        for H in planes:
            if H>>p&1: continue
            parts=[b&H for b in B[1:]]
            if not any(parts) or any(m.bit_count()==1 for m in parts): continue
            cut=[-x[i][c] for c,m in enumerate(parts) for i in list(bits(m))[:2]]
            cut.extend(x[i][c] for c,m in enumerate(parts) if not m for i in bits(H))
            f.add(cut)
            cuts+=1
        if not cuts:
            assert all(B) and sum(b.bit_count() for b in B)==sum(B).bit_count()
            for rank,flats in [(2,lines),(3,planes)]:
                for m in flats:
                    counts=[(m&b).bit_count() for b in B]
                    assert sum(k>0 for k in counts)<=rank and (not any(counts) or 1 in counts)
            assert all(any(m>>i&1 and any((m&d).bit_count()>=2 for d in B if d!=b)
                           for m in lines) for b in B for i in bits(b))
            return "SAT",B
    return "UNKNOWN",None

for k,J in enumerate(reps):
    F,L,P=host(J)
    tally=Counter()
    pending=[]
    for p in range(len(F)):
        groups=[list(bits(m^(1<<p))) for m in L if m>>p&1]
        qlines=[tuple(j for j,G in enumerate(groups) if H>>G[0]&1) for H in P if H>>p&1]
        assert sum(len(l)*(len(l)-1) for l in qlines)==len(groups)*(len(groups)-1)
        f,y=quotient_formula(groups,qlines)
        f.s.conf_budget(10000)
        ans=f.s.solve_limited()
        if ans is False:
            tally["quotient UNSAT"]+=1
        else:
            x=add_lift(f,y,p,F,L,P,groups)
            status,B=exact_lift(f,x,p,F,L,P,t0+270)
            tally[("quotient SAT" if ans is True else "quotient unknown",status)]+=1
            if B:
                print("CORE",k,p,[list(bits(b)) for b in B],flush=True)
            if status=="UNKNOWN": pending.append(p)
        f.s.delete()
    print("host",k,"results",dict(tally),"unresolved singletons",pending,
          "seconds",round(monotonic()-t0,2),flush=True)
```
