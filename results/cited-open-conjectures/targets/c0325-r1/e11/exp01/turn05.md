```python
from itertools import combinations
from functools import reduce
from math import gcd
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
import numpy as np

start = monotonic()
edges = [(0,2),(1,3),(2,3),(3,4),(4,5),(5,6),(6,7)]
adj = [[v for u,v in edges if u==i]+[u for u,v in edges if v==i] for i in range(8)]
todo = [tuple(int(i==j) for i in range(8)) for j in range(8)]
roots = set(todo)
while todo:
    a = todo.pop()
    for i,nb in enumerate(adj):
        b = a[:i]+(sum(a[j] for j in nb)-a[i],)+a[i+1:]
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

def host(J):
    F=sorted({prim(a[i] for i in range(8) if i not in J) for a in roots}-{()})
    A=np.array(F,dtype=np.int64)
    ij=np.array(list(combinations(range(len(F)),2)))
    a,b=A[ij].transpose(1,0,2)
    wedge=np.array([a[:,i]*b[:,j]-a[:,j]*b[:,i] for i,j in combinations(range(4),2)]).T
    lines={}
    for pair,v in zip(ij.tolist(),wedge):
        lines.setdefault(prim(v),set()).update(pair)
    ijk=np.array(list(combinations(range(len(F)),3)))
    a,b,c=A[ijk].transpose(1,0,2)
    def det(i,j,k):
        return (a[:,i]*(b[:,j]*c[:,k]-b[:,k]*c[:,j])-
                a[:,j]*(b[:,i]*c[:,k]-b[:,k]*c[:,i])+
                a[:,k]*(b[:,i]*c[:,j]-b[:,j]*c[:,i]))
    ker=np.array([(-1)**l*det(*(j for j in range(4) if j!=l)) for l in range(4)]).T
    rays=sorted({prim(v) for v in ker}-{()})
    planes=[tuple(map(int,np.flatnonzero(A@v==0))) for v in rays]
    return F, sorted(tuple(sorted(l)) for l in lines.values()), sorted(planes)

def automorphisms(n,L,P):
    # Paired individualization/refinement. Only the final explicitly
    # verified element bijections are used to transfer UNSAT results.
    ls=set(L); ps=set(P)
    edges=[(2,l) for l in L if len(l)>=3]+[(3,h) for h in P if len(h)>=5]
    inc=[[] for i in range(n)]
    for j,(d,h) in enumerate(edges):
        for i in h: inc[i].append(j)
    def sig(c):
        ec=[(d,tuple(sorted(c[i] for i in h))) for d,h in edges]
        return [(c[i],tuple(sorted(ec[j] for j in inc[i]))) for i in range(n)]
    def iso(a,b):
        while True:
            u,v=sig(a),sig(b)
            dic={s:j for j,s in enumerate(sorted(set(u+v)))}
            aa=[dic[s] for s in u]; bb=[dic[s] for s in v]
            ca=Counter(aa)
            if ca!=Counter(bb): return None
            if len(ca)==len(set(a)): break
            a,b=aa,bb
        a,b=aa,bb
        if len(ca)==n:
            t=tuple(b.index(j) for j in a)
            if (all(tuple(sorted(t[i] for i in h)) in ls for h in L) and
                all(tuple(sorted(t[i] for i in h)) in ps for h in P)):
                return t
            return None
        _,k=min((v,k) for k,v in ca.items() if v>1)
        i=a.index(k)
        label=max(a)+1
        aa=a.copy(); aa[i]=label
        for j in range(n):
            if b[j]!=k: continue
            bb=b.copy(); bb[j]=label
            t=iso(aa,bb)
            if t is not None: return t
        return None
    orbits=[]
    unseen=set(range(n))
    while unseen:
        p=min(unseen)
        orb=[p]
        a=[int(i==p) for i in range(n)]
        for q in sorted(unseen-{p}):
            t=iso(a,[int(i==q) for i in range(n)])
            if t is not None:
                assert t[p]==q and len(set(t))==n
                orb.append(q)
        unseen.difference_update(orb)
        orbits.append(orb)
    return orbits

class CNF:
    def __init__(self):
        self.n=0
        self.cl=[]
    def var(self):
        self.n+=1
        return self.n
    def add(self,*lits):
        self.cl.append(list(lits))
    def amo(self,x):
        for a,b in combinations(x,2): self.add(-a,-b)
    def any(self,x):
        if len(x)==1: return x[0]
        u=self.var()
        self.add(-u,*x)
        for a in x: self.add(-a,u)
        return u
    def multi(self,x,reverse=True):
        v=self.var()
        for a,b in combinations(x,2): self.add(-a,-b,v)
        if reverse:
            for j in range(len(x)): self.add(-v,*(x[:j]+x[j+1:]))
        return v

def build(F,L,P,p):
    n=len(F)
    groups=[tuple(i for i in l if i!=p) for l in L if p in l]
    lines=[[j for j,g in enumerate(groups) if g[0] in H] for H in P if p in H]
    cn=CNF()
    y=[[cn.var() for c in range(3)] for g in groups]
    for row in y: cn.amo(row)
    for c in range(3): cn.add(*(row[c] for row in y))
    for j in range(len(y)):
        cn.add(-y[j][2],*(row[1] for row in y[:j]))
    def add_lines(rows,ls,quotient):
        bad=[[[] for c in range(3)] for row in rows]
        for l in ls:
            if len(l)==2:
                for c in range(3): cn.add(-rows[l[0]][c],-rows[l[1]][c])
                continue
            C=[[rows[i][c] for i in l] for c in range(3)]
            u=[cn.any(col) for col in C]
            v=[cn.multi(col) for col in C]
            cn.add(*(-t for t in u))
            if not quotient: cn.amo(v)
            for c in range(3):
                cn.add(-v[c],*(u[d] for d in range(3) if d!=c))
                for i,j in combinations(l,2):
                    cn.add(-rows[i][c],-rows[j][c],
                           *(rows[k][d] for k in l if k not in (i,j) for d in range(3) if d!=c))
                for i in l: bad[i][c].extend(v[d] for d in range(3) if d!=c)
        for i,row in enumerate(rows):
            for c,a in enumerate(row): cn.add(-a,*bad[i][c])
    add_lines(y,lines,True)
    x=[[cn.var() for c in range(3)] if i!=p else [] for i in range(n)]
    z=[cn.any(row) if row else None for row in x]
    for j,g in enumerate(groups):
        for c in range(3):
            cn.add(-y[j][c],*(x[i][c] for i in g))
            for i in g:
                cn.add(-x[i][c],y[j][c])
                cn.add(-z[i],-y[j][c],x[i][c])
    add_lines(x,[l for l in L if p not in l],False)
    dep={t for l in L for t in combinations(l,3)}
    for H in P:
        if p in H: continue
        C=[[x[i][c] for i in H] for c in range(3)]
        u=[cn.any(col) for col in C]
        # If selected points span this plane, its induced nice partition
        # has rank=3 parts (Prop. 2.1(iii)); all three colors must occur.
        for a,b,d in combinations(H,3):
            if (a,b,d) not in dep:
                for t in u: cn.add(-z[a],-z[b],-z[d],t)
        if len(H)>=6:
            v=[cn.multi(col,False) for col in C]
            cn.add(*(-t for t in v))
    # Every unsafe p witnesses a pair in one of these groups. Relabel
    # that pair's color as 0, keeping colors 1 and 2 in first-use order.
    anchors=[(a,b) for g in groups for a,b in combinations(g,2)]
    return cn,x,anchors

def check(B,L,P):
    sets=list(map(set,B))
    assert all(sets) and sum(map(len,sets))==len(set.union(*sets))
    for r,flats in [(2,L),(3,P)]:
        for H in flats:
            counts=[len(c.intersection(H)) for c in sets]
            assert sum(k>0 for k in counts)<=r and (not any(counts) or 1 in counts)
    assert all(any(i in l and any(len(d.intersection(l))>=2 for d in sets if d!=c) for l in L)
               for c in sets for i in c)

for k,J in [(1,(0,1,2,4)),(3,(0,1,4,6))]:
    F,L,P=host(J)
    O=automorphisms(len(F),L,P)
    print("HOST",k,"certified singleton orbits",O,"seconds",round(monotonic()-start,2),flush=True)
    for orb in O:
        p=orb[0]
        cn,x,anchors=build(F,L,P,p)
        pending=[]
        unsat=0
        with Solver(name="cadical195",bootstrap_with=cn.cl) as s:
            for a,b in anchors:
                if monotonic()>start+270:
                    pending.append((a,b))
                    continue
                s.conf_budget(30000)
                ans=s.solve_limited(assumptions=[x[a][0],x[b][0]])
                if ans is False: unsat+=1
                elif ans is None: pending.append((a,b))
                else:
                    model=set(s.get_model())
                    B=[[p]]+[[i for i,row in enumerate(x) if row and row[c] in model] for c in range(3)]
                    check(B,L,P)
                    print("VERIFIED CORE",k,B,flush=True)
                    break
            print("singleton",p,"orbit size",len(orb),"pair cases",len(anchors),"UNSAT",unsat,
                  "pending",pending,"conflicts",s.accum_stats()["conflicts"],
                  "seconds",round(monotonic()-start,2),flush=True)
```
