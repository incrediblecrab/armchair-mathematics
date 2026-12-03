```python
from itertools import combinations, product
from collections import Counter
from math import comb
from time import monotonic
from pysat.formula import IDPool
from pysat.solvers import Solver

# At the maximal-p cut consider exactly 11 uncovered suffix vertices U.
# P is triangle-free because U contains a red edge. Call c bad when
# c misses both ends of a red edge of P. Then T=U+c is triangle-free.
# TWO bad columns are impossible: the second needs >=6 blue hits on U
# (its red neighbours in U are blue-complete), but it can send at most
# 42-37=5 blue edges into T by the AP6 bound on 13 vertices.
# In the one-bad case every other covered column is eligible for the
# ordered pair restrictions of turn 9 on T: contract P by blue union
# and delete the blue edge from the new minimum to the distinguished c.
# This deletion preserves AP6-freeness; the red-pair intersection
# condition uses only the original K4-free suffix, not the new root.
L3=[0,0,0,1,2,4,6,9,12,16,20,29,37]
L4=[0,0,0,0,1,2,3,5,7,9,12,15,18,22,26,30,39,47,58]
def cap(n): return comb(n,2) if n<5 else 4*n-10
allow={37:{(3,4),(4,3),(4,4),(5,3)},38:{(4,3)}}
start=monotonic()

class Projection:
    def __init__(self,p):
        self.pool=IDPool()
        self.T=self.pool.id()
        self.F=-self.T
        self.C=[[self.T]]
        self.cache={}
        V=self.V=tuple(range(14))
        P=V[:p]
        D=self.D=V[p:]
        B=self.B={e:self.pool.id() for e in combinations(V,2)}
        def edges(q):return [B[e] for e in combinations(q,2)]
        def incident(i,q):return [B[min(i,j),max(i,j)] for j in q if i!=j]
        def red(q):return self.AND(-b for b in edges(q))
        for q in combinations(P,3): self.cl(*edges(q))
        for q in combinations(D,4): self.cl(*edges(q))
        for q in combinations(V,5): self.cl(*edges(q))
        for a,b,c,d,e,f in combinations(V,6):
            self.cl(-B[a,f],-B[b,f],-B[b,e],-B[c,e],-B[c,d])
        for a in P:
            self.cl(self.ge(self.sort(incident(a,V)),6))
            self.cl(-self.ge(self.sort([-b for b in incident(a,P)]),6))
        bad=self.bad={c:self.OR(red((i,j,c)) for i,j in combinations(P,2)) for c in D}
        for c,d in combinations(D,2): self.cl(-bad[c],-bad[d])
        X=self.X={c:[self.pool.id() for _ in range(9)] for c in D}
        # e(U)>=29 and cap(U+c)=38 imply x_c<=9.
        for c in D:
            for a,b in zip(X[c],X[c][1:]): self.cl(-b,a)
            self.cl(*incident(c,P))
            self.cl(-bad[c],self.ge(X[c],6))
            inc=self.sort(incident(c,V)+X[c])
            self.cl(self.ge(inc,6));self.cl(-self.ge(inc,17))

        self.eu={a:self.pool.id() for a in range(29,35)}
        self.cl(*self.eu.values())
        for a,b in combinations(self.eu.values(),2):self.cl(-a,-b)
        self.m={m:self.pool.id() for m in range(L4[25-p],cap(25-p)+1)}
        self.cl(*self.m.values())
        for a,b in combinations(self.m.values(),2):self.cl(-a,-b)
        xs=sum(X.values(),[])
        suf=self.sort(edges(D)+xs)
        total=self.sort(edges(V)+xs)
        for e,g in self.eu.items():
            self.cl(-g,self.ge(total,87-e));self.cl(-g,-self.ge(total,91-e))
            self.cl(-g,self.ge(self.sort(xs),66-2*e))
            for m,selector in self.m.items():
                self.cl(-g,-selector,self.ge(suf,m-e))
                self.cl(-g,-selector,-self.ge(suf,m+1-e))

        # In a blue clique of nonbad columns A, P+A is triangle-free.
        for h in range(1,len(D)+1):
            for A in combinations(D,h):
                good=self.AND([-bad[c] for c in A]+edges(A))
                n=p+h
                if n>12:
                    self.cl(-good)
                else:
                    ints=self.sort(edges(P+A))
                    self.cl(-good,self.ge(ints,L3[n]))
                    for a in P+A:
                        self.cl(-good,-self.ge(self.sort([-b for b in incident(a,P+A)]),6))
                    if n==12:
                        # Any outsider v contributes <=42-e(P+A) hits.
                        for v in set(V)-set(P+A):
                            outside=self.sort(incident(v,P+A))
                            for m in (37,38):
                                self.cl(-good,-self.ge(ints,m),-self.ge(outside,43-m))

                # For every subset A, use both the actual suffix U+A
                # and the AP6-free contraction root+U+A; root hits all A.
                z=self.sort(sum((X[c] for c in A),[])+edges(A))
                for e,g in self.eu.items():
                    lo=max(L4[11+h],L4[12+h]-h)
                    hi=min(cap(11+h),cap(12+h)-h)
                    self.cl(-g,self.ge(z,lo-e));self.cl(-g,-self.ge(z,hi-e+1))
                    if h==1:
                        c=A[0]
                        self.cl(-g,-bad[c],self.ge(z,37-e))
                    if h==2:
                        # A red suffix pair's common red neighbours in U
                        # are blue-complete, hence at most five.
                        self.cl(-g,-red(A),self.ge(z,6))
                    if h==3:
                        self.cl(-g,-red(A),self.ge(z,11))

        for b in D:
            O=tuple(c for c in D if c!=b)
            for e,g in self.eu.items():
                for et in (37,38):
                    d=et-e
                    active=self.AND([bad[b],g,self.ge(X[b],d),-self.ge(X[b],d+1)])
                    if active==self.F:continue
                    deg={c:self.sort(X[c]+[B[min(c,b),max(c,b)]]) for c in O}
                    for c in O:self.cl(-active,-self.ge(deg[c],43-et))
                    for c,j in combinations(O,2):
                        opts=[]
                        for i,k in allow[et]:
                            opts.append(self.AND([self.ge(deg[c],i),-self.ge(deg[c],i+1),
                                                  self.ge(deg[j],k),-self.ge(deg[j],k+1)]))
                        self.cl(-active,B[c,j],*opts)
                    for q in combinations(O,3):self.cl(-active,*edges(q))
        self.anybad=self.OR(bad.values())

    def cl(self,*ls):
        a=set(ls)
        if self.T in a or any(-i in a for i in a):return
        a.discard(self.F)
        self.C.append(sorted(a,key=abs))
    def OR(self,ls):
        a=set(ls)
        if self.T in a or any(-i in a for i in a):return self.T
        a.discard(self.F)
        if not a:return self.F
        if len(a)==1:return a.pop()
        k=tuple(sorted(a))
        if k not in self.cache:
            z=self.cache[k]=self.pool.id()
            self.C.append([-z,*k])
            self.C.extend([[z,-a] for a in k])
        return self.cache[k]
    def AND(self,ls):return -self.OR(-x for x in ls)
    def ge(self,u,k):return self.T if k<=0 else self.F if k>len(u) else u[k-1]
    def sort(self,x):
        if not x:return []
        def merge(a):
            if len(a)==1:return a
            h=len(a)//2
            pairs=list(zip(a[:h],a[h:]))
            return merge([self.OR(q) for q in pairs])+merge([self.AND(q) for q in pairs])
        def net(a):
            if len(a)==1:return a
            h=len(a)//2
            return merge(net(a[:h])+net(a[h:])[::-1])
        return net(x+[self.F]*((1<<(len(x)-1).bit_length())-len(x)))[:len(x)]

def rup(C,units,proof):
    with Solver(name='m22',bootstrap_with=C) as s:
        for x in units:s.add_clause([x])
        n=0
        for line in proof:
            w=line.split()
            if not w or w[0]=='d':continue
            q=list(map(int,w));assert q.pop()==0
            assert not s.propagate(assumptions=[-a for a in q])[0],n
            s.add_clause(q);n+=1
            if not q:return n
        assert not s.propagate()[0]
        return n

for p in (12,11,10,9,8):
    f=Projection(p)
    def check(units,budget):
        with Solver(name='g4',bootstrap_with=f.C,with_proof=True) as s:
            for u in units:s.add_clause([u])
            s.conf_budget(budget)
            ans=s.solve_limited()
            if ans is False:return 'RUP',rup(f.C,units,s.get_proof() or [])
            if ans is None:return 'UNKNOWN',None
            pos=set(s.get_model())
            return 'projection',(next(m for m,g in f.m.items() if g in pos),
                 next(e for e,g in f.eu.items() if g in pos),
                 tuple(sum(b in pos for b in f.X[c]) for c in f.D),
                 hex(sum(1<<j for j,b in enumerate(f.B.values()) if b not in pos)))
    for bad in (True,False):
        unit=f.anybad if bad else -f.anybad
        ans,details=check([unit],18000)
        print("p,u,bad =",p,11,bad,ans,details,flush=True)
        if ans=='RUP' or monotonic()-start>235:continue
        groups={}
        for m,g in sorted(f.m.items(),reverse=True):
            if monotonic()-start>245:break
            ans,details=check([unit,g],9500)
            groups[m]=(ans,details if ans=='RUP' else None)
        print("  suffix blue-edge counts",groups,flush=True)
    if monotonic()-start>245:break
```
