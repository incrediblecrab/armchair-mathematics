```python
from itertools import combinations
from functools import reduce
from math import gcd
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
import numpy as np

start = monotonic()
reps = [(0,1,2,3),(0,1,2,4),(0,1,3,4),(0,1,4,6),(0,2,4,5),(1,2,3,4)]
edges = [(0,2),(1,3),(2,3),(3,4),(4,5),(5,6),(6,7)]
unit = [tuple(int(i==j) for i in range(8)) for j in range(8)]
roots = set(unit)
todo = list(unit)
while todo:
    a = todo.pop()
    for i in range(8):
        b = list(a)
        b[i] = -a[i] + sum(a[v] for u,v in edges if u==i) + sum(a[u] for u,v in edges if v==i)
        b = tuple(b)
        if b not in roots:
            roots.add(b)
            todo.append(b)
assert len(roots)==240

def prim(v):
    v = tuple(map(int,v))
    g = reduce(gcd,v,0)
    if not g: return ()
    if next(x for x in v if x)<0: g=-g
    return tuple(x//g for x in v)

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def host(J):
    F = sorted({prim([a[i] for i in range(8) if i not in J]) for a in roots}-{()})
    n=len(F)
    A=np.array(F,dtype=np.int64)
    ij=np.array(list(combinations(range(n),2)))
    a,b=A[ij].transpose(1,0,2)
    wedge=np.array([a[:,i]*b[:,j]-a[:,j]*b[:,i] for i,j in combinations(range(4),2)]).T
    lines={}
    for (i,j),v in zip(ij.tolist(),wedge):
        k=prim(v)
        lines[k]=lines.get(k,0)|(1<<i)|(1<<j)
    ijk=np.array(list(combinations(range(n),3)))
    a,b,c=A[ijk].transpose(1,0,2)
    def det(i,j,k):
        return (a[:,i]*(b[:,j]*c[:,k]-b[:,k]*c[:,j])-
                a[:,j]*(b[:,i]*c[:,k]-b[:,k]*c[:,i])+
                a[:,k]*(b[:,i]*c[:,j]-b[:,j]*c[:,i]))
    ker=np.array([(-1)**l*det(*(j for j in range(4) if j!=l)) for l in range(4)]).T
    rays=sorted({prim(v) for v in ker}-{()})
    planes=[sum(1<<int(i) for i in np.flatnonzero(A@v==0)) for v in rays]
    return F, sorted(lines.values()), sorted(planes)

def contraction(lines,planes,e):
    pts=[m for m in lines if m>>e & 1]
    ls=[sum(1<<j for j,m in enumerate(pts) if p&m==m) for p in planes if p>>e & 1]
    assert sum(m.bit_count()*(m.bit_count()-1) for m in ls)==len(pts)*(len(pts)-1)
    return len(pts),ls

class Core:
    def __init__(self,n,lines,planes,r):
        self.n,self.r,self.lines,self.planes=n,r,lines,planes
        self.x=x=[[1+i*r+c for c in range(r)] for i in range(n)]
        self.top=n*r
        self.s=s=Solver(name="g4")
        add=s.add_clause
        for row in x:
            for a,b in combinations(row,2): add([-a,-b])
        for c in range(r): add([row[c] for row in x])
        for a,b in combinations(x,2): add([-a[0],-b[0]])
        for i in range(n):
            for c in range(2,r): add([-x[i][c]]+[x[j][c-1] for j in range(i)])
        bad=[[[] for _ in range(r)] for _ in range(n)]
        for m in lines:
            L=list(bits(m))
            if len(L)==2:
                for c in range(1,r): add([-x[L[0]][c],-x[L[1]][c]])
                continue
            present=[]
            for c in range(r):
                u=self.var()
                present.append(u)
                row=[x[i][c] for i in L]
                add([-u]+row)
                for a in row: add([-a,u])
            for a,b,d in combinations(present,3): add([-a,-b,-d])
            multis=[]
            for c in range(1,r):
                v=self.var()
                multis.append(v)
                row=[x[i][c] for i in L]
                for a,b in combinations(row,2): add([-a,-b,v])
                for j in range(len(row)): add([-v]+row[:j]+row[j+1:])
                add([-v]+present[:c]+present[c+1:])
                for i in L:
                    for d in range(r):
                        if d!=c: bad[i][d].append(v)
            for a,b in combinations(multis,2): add([-a,-b])
        for i in range(n):
            for c in range(r): add([-x[i][c]]+bad[i][c])

        # No rank-three flat can carry four colors. Positive occurrence
        # forces a presence flag; the reverse implication isn't needed.
        for m in planes:
            if m.bit_count()<4: continue
            L=list(bits(m))
            us=[self.var() for c in range(4)]
            for i in L:
                for c in range(4): add([-x[i][c],us[c]])
            add([-u for u in us])
        self.cuts=0

    def var(self):
        self.top+=1
        return self.top

    def find(self,e,budget,deadline):
        s=self.s
        while monotonic()<deadline:
            s.conf_budget(budget)
            z=s.solve_limited(assumptions=[self.x[e][0]])
            if z is None: return "UNKNOWN",None
            if not z: return "UNSAT",None
            model=set(s.get_model())
            B=[sum(1<<i for i in range(self.n) if self.x[i][c] in model) for c in range(self.r)]
            fail=0
            for H in self.planes:
                parts=[m&H for m in B]
                if not any(parts) or any(m.bit_count()==1 for m in parts): continue
                cut=[-self.x[i][c] for c,m in enumerate(parts) for i in list(bits(m))[:2]]
                cut += [self.x[i][c] for c,m in enumerate(parts) if not m for i in bits(H)]
                s.add_clause(cut)
                fail+=1
            self.cuts+=fail
            if not fail:
                assert all(B) and B[0]==1<<e
                for m,rank in [(a,2) for a in self.lines]+[(a,3) for a in self.planes]:
                    counts=[(m&b).bit_count() for b in B]
                    assert sum(k>0 for k in counts)<=rank and (not any(counts) or 1 in counts)
                assert all(any(m>>i&1 and any((m&d).bit_count()>=2 for d in B if d!=b)
                               for m in self.lines) for b in B for i in bits(b))
                return "SAT",B
        return "UNKNOWN",None

H=[host(J) for J in reps]
for k,(F,L,P) in enumerate(H):
    tally=Counter()
    for e in range(len(F)):
        n,ls=contraction(L,P,e)
        s=Core(n,ls,[],3)
        for p in range(n):
            status,B=s.find(p,2000,start+85)
            tally[n,status]+=1
            if B: print("CONTRACTION CORE",k,e,p,B,flush=True)
        s.s.delete()
    print("rank3",k,sorted(tally.items()),"secs",round(monotonic()-start,2),flush=True)

for k,(F,L,P) in enumerate(H):
    s=Core(len(F),L,P,4)
    tally=Counter()
    pending=[]
    for p in range(len(F)):
        status,B=s.find(p,4000,start+265)
        tally[status]+=1
        if status=="UNKNOWN": pending.append(p)
        if B: print("RANK4 CORE",k,p,[list(bits(b)) for b in B],flush=True)
    print("rank4",k,dict(tally),"pending",pending,"cuts",s.cuts,
          "conflicts",s.s.accum_stats()["conflicts"],"secs",round(monotonic()-start,2),flush=True)
    s.s.delete()
```
