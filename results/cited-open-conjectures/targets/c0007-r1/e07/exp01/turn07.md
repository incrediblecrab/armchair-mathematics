```python
from itertools import combinations
from math import comb
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Audit the slot indexing in turn 6 before relying on its exclusions.
def slots(V,B,dirs):
    D=set(B)
    out=[]
    for dr in dirs:
        a=int(dr[0]=='c')
        groups={}
        for e in D:
            groups.setdefault(e[a],[]).append(e)
        out.append(tuple(sorted(groups)))
        op=min if dr[1]=='+' else max
        D-={op(g,key=lambda e:e[1-a]) for g in groups.values()}
    return out,D

v=tuple(range(18))
band={e for e in combinations(v,2) if e[1]-e[0]<=4}
out,D=slots(v,band,('c+','r-','c+','r+'))
assert not D and list(map(len,out))==[17,16,15,14]
correct=[v[1:],v[1:-1],v[2:-1],v[2:-2]]
assert out==correct
wrong=[v[1:],v[:-2],v[3:],v[:-4]]
print("Turn 6 outward slot ranges INVALID: missed occupied slots",
      [sorted(set(a)-set(b)) for a,b in zip(out,wrong)],
      "on AP6-free extremal band graph. Withdraw all 13 turn-6 exclusions.",flush=True)

# Order-independent certificate that the 57-edge branch nevertheless requires
# a very specific *ordered* projection. At any maximal-p cut let U be all
# suffix vertices red to the entire prefix P and C the other suffix vertices.
# For p>=6, P contains a red edge. Thus U is red-triangle-free, |U|<=12.
# If |U|=12, for every c in C, U+c contains a red triangle through c
# (the independently established 13-vertex obstruction). Its other two
# vertices are red to all P. Therefore c's blue neighbours in P cover
# EVERY red edge of P. This restriction holds simultaneously for all c.
# The same restriction applies to any c when U+c is not triangle-free.
#
# Project away U but retain the order on P+C. Each prefix vertex still
# has its full global blue degree. For each c retain the integer x_c of
# omitted blue incidences. Necessary union-size inequalities on x use
# red cliques in the projection. No projection model is a 25-witness.

L3=[0,0,0,1,2,4,6,9,12,16,20,29,37]
L4=[0,0,0,0,1,2,3,5,7,9,12,15,18,22,26,30,39,47,58]
def cap(n): return comb(n,2) if n<5 else 4*n-10

class Projection:
    def __init__(self,p,u,m=None):
        self.pool=IDPool()
        self.one=self.pool.id()
        self.F=-self.one
        self.clauses=[[self.one]]
        self.cache={}
        self.V=V=tuple(range(1,26-u))
        self.P=P=V[:p]
        self.C=C=V[p:]
        self.B=B={e:self.pool.id() for e in combinations(V,2)}
        order=lambda i,j:(min(i,j),max(i,j))
        def red(q): return self.AND(-B[e] for e in combinations(q,2))
        def edges(q): return [B[e] for e in combinations(q,2)]
        for q in combinations(P,3): self.add(*edges(q))
        for q in combinations(C,4): self.add(*edges(q))
        for q in combinations(V,5): self.add(*edges(q))
        for a,b,c,d,e,f in combinations(V,6):
            self.add(-B[a,f],-B[b,f],-B[b,e],-B[c,e],-B[c,d])
        for a in P:
            inc=[B[order(a,j)] for j in V if j!=a]
            self.bound([-x for x in inc],len(inc)-6)
            self.bound([-B[order(a,j)] for j in P if j!=a],5)

        # x[c][i-1] means x_c>=i. These are counts, not shared labels
        # on U, so ignoring intersection information is a relaxation.
        x={c:[self.pool.id() for _ in range(u)] for c in C}
        self.x=x
        for c in C:
            for a,b in zip(x[c],x[c][1:]): self.add(-b,a)
            inc=[B[order(c,j)] for j in V if j!=c]+x[c]
            self.bound([-b for b in inc],len(inc)-6)
            self.bound(inc,16)
            self.add(*(B[a,c] for a in P))
        # Bad(c): some red prefix edge has both endpoints red to c.
        # Then U+c is triangle-free; c has <=5 red neighbours in U,
        # and deleting c costs at least L3[u+1]-e_B(U).
        bad={c:self.OR(red((a,b,c)) for a,b in combinations(P,2)) for c in C}
        self.bad=bad
        for c in C:
            if u==12: self.add(-bad[c])
            elif u>5: self.add(-bad[c],x[c][u-6])
        # Every red clique A in P+C has at most M[5-|A|] common red
        # neighbours in U. Prefix vertices have zero blue hits on U.
        # A-only suffix cliques have the stronger suffix red-K4 bound.
        M={1:0,2:5,3:12,4:18}
        for h in (2,3,4):
            for q in combinations(V,h):
                w=tuple(c for c in q if c in x)
                if not w: continue
                k=(4 if len(w)==h else 5)-h
                if k<=0: continue
                need=u-M[k]
                if need>0:
                    hits=[a for c in w for a in x[c]]
                    self.bound([-a for a in hits],len(hits)-need,red(q))

        # Fix the unknown e(U) by exhaustive selectors. The lower bound
        # is for red-triangle-free U, and the upper bound is AP6 peeling.
        es=edges(C)
        xu=[a for c in C for a in x[c]]
        self.sel={}
        for e in range(L3[u],cap(u)+1):
            g=self.sel[e]=self.pool.id()
            alls=edges(V)+xu
            self.bound(alls,90-e,g)
            self.bound([-a for a in alls],len(alls)-(87-e),g)
            s=25-p
            lo=L4[s] if m is None else m
            # Contract P to one minimum with blue-union row C.
            hi=min(cap(s),cap(s+1)-len(C))
            if m is not None: hi=min(hi,m)
            ys=es+xu
            self.bound(ys,hi-e,g)
            self.bound([-a for a in ys],len(ys)-(lo-e),g)
            # Every u in U has all of its blue neighbours in U+C.
            self.bound([-a for a in xu],len(xu)-(6*u-2*e),g)
            if u<12:
                for c in C:
                    z=L3[u+1]-e
                    if 0<z<=u: self.add(-g,-bad[c],x[c][z-1])
                    if z>u: self.add(-g,-bad[c])
        self.add(*self.sel.values())

    def add(self,*l):
        a=set(l)
        if self.one in a or any(-i in a for i in a): return
        a.discard(self.F)
        self.clauses.append(sorted(a,key=abs))
    def OR(self,it):
        a=set(it)
        if self.one in a or any(-i in a for i in a): return self.one
        a.discard(self.F)
        if not a: return self.F
        if len(a)==1: return a.pop()
        k=tuple(sorted(a))
        if k not in self.cache:
            z=self.cache[k]=self.pool.id()
            self.clauses.append([-z,*k])
            self.clauses.extend([[z,-i] for i in k])
        return self.cache[k]
    def AND(self,it): return -self.OR(-i for i in it)
    def bound(self,ls,k,g=None):
        k-=ls.count(self.one)
        ls=[a for a in ls if abs(a)!=self.one]
        if k>=len(ls): return
        guard=[] if g is None else [-g]
        if k<0: self.add(*guard); return
        cs=CardEnc.atmost(ls,k,vpool=self.pool,encoding=EncType.seqcounter).clauses
        self.clauses.extend([*guard,*c] for c in cs)

def rup(cs,proof):
    with Solver(name='m22',bootstrap_with=cs) as s:
        n=0
        for line in proof:
            w=line.split()
            if not w or w[0]=='d': continue
            q=list(map(int,w))
            assert q.pop()==0
            ok,_=s.propagate(assumptions=[-a for a in q])
            assert not ok,("non-RUP addition",n)
            s.add_clause(q)
            n+=1
            if not q: return n
        assert not s.propagate()[0],"missing terminal conflict"
        return n

start=monotonic()
cases=[(8,12,57),(8,12,None),(9,12,None),(10,12,None),
       (11,12,None),(12,12,None),(8,11,56),(8,12,56),
       (8,10,55),(8,11,55),(8,12,55),(9,11,None),(10,11,None),
       (11,11,None),(12,11,None)]
for p,u,m in cases:
    if monotonic()-start>235: break
    f=Projection(p,u,m)
    with Solver(name='g4',bootstrap_with=f.clauses,with_proof=True) as sol:
        sol.conf_budget(19000)
        ans=sol.solve_limited()
        if ans is False:
            print("checked projection UNSAT",(p,u,m),"RUP additions",
                  rup(f.clauses,sol.get_proof() or []),flush=True)
        elif ans is True:
            pos={i for i in sol.get_model() if i>0}
            yes=lambda a:(a in pos if a>0 else -a not in pos)
            mask=sum(1<<j for j,(edge,a) in enumerate(f.B.items()) if not yes(a))
            print("feasible projection ONLY",(p,u,m),"red mask",hex(mask),
                  "e(U)",[e for e,g in f.sel.items() if yes(g)],
                  "x",[sum(map(yes,f.x[c])) for c in f.C],
                  "bad",[c for c in f.C if yes(f.bad[c])],flush=True)
        else:
            print("UNKNOWN",(p,u,m),flush=True)
```
