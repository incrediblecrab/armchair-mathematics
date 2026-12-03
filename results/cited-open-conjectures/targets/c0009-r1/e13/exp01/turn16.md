```python
from functools import lru_cache
from collections import Counter
import time
from pysat.solvers import Solver

# Ordered disjoint-track projection, but with no permutation variables.
# Use one copy of the track rectangles in each terminal order. Two
# lists of maximal closing-red rectangles describe the same multiset
# iff their left-column masks have identical multiplicities: the
# right side of a maximal rectangle is determined by the left side.
# Equate singleton marginals immediately; separate higher-order
# discrepancies lazily. UNSAT at any stage is a valid exclusion.
class F:
    def __init__(self):
        self.n=1
        self.cl=[[1]]
    def var(self):
        self.n+=1
        return self.n
    def add(self,*a):
        if 1 not in a:self.cl.append([v for v in a if v!=-1])
    def gate(self,x,y,z):
        if x==1 or y==z==1:return 1
        if y==-1 or z==-1 or x in (y,z) or y==-z:return x
        if x==-1 and y==1:return z
        if x==-1 and (z==1 or y==z):return y
        t=self.var()
        self.add(-x,t);self.add(-y,-z,t);self.add(-t,x,y);self.add(-t,x,z)
        return t
    def card(self,W):
        a=[1]
        for x in W:
            a=[1]+[self.gate(a[i] if i<len(a) else -1,x,a[i-1])
                   for i in range(1,len(a)+1)]
        return a[1:]
    def same_count(self,U,V):
        for x,y in zip(self.card(U),self.card(V)):
            self.add(-x,y);self.add(x,-y)
    def mat(self,m,n):
        return [[self.var() for _ in range(n)] for _ in range(m)]

def triple(f,k,B,Z):
    l=len(B);h=len(B[0]);r=len(Z[0]);n=l+h+r
    cuts=(0,l,l+h,n)
    g=[0]*l+[1]*h+[2]*r
    E={(x,l+j):B[x][j] for x in range(l) for j in range(h)}
    E.update({(x,n-1-y):Z[x][y] for x in range(l) for y in range(r)})
    @lru_cache(None)
    def path(i,j,s,right):
        if j-i+1<s:return -1
        if s==1 or g[i]==g[j]:return 1
        red=-E.get((i,j),1)
        if right:return f.gate(path(i+1,j,s,1),red,path(i,j-1,s-1,0))
        return f.gate(path(i,j-1,s,0),red,path(i+1,j,s-1,1))
    for v in range(n):
        f.add(-path(v,n-1,k+1,0));f.add(-path(0,v,k+1,1))
    path.cache_clear()
    short=set()
    def dfs(v,lo,hi,right,ed):
        need=k-len(ed)
        if hi-lo+1<need:return
        if min(hi,cuts[g[v]+1]-1)-max(lo,cuts[g[v]])+1>=need:
            short.add(tuple(sorted(ed)))
            return
        if len(ed)>=5:return
        for y in range(lo,hi+1):
            e=E.get((min(y,v),max(y,v)))
            if e is None:continue
            a,b=(lo,y-1) if right else (y+1,hi)
            if b-a+1>=need-1:dfs(y,a,b,not right,ed+(e,))
    for v in range(n):
        dfs(v,v+1,n-1,True,())
        dfs(v,0,v-1,False,())
    f.cl.extend(sorted(short))

def check(k,l,r,seconds):
    L,R=k-l,k-r
    h=k-6+l+r
    f=F()
    Z=f.mat(L,R)
    mats=[(f.mat(L,h),f.mat(R,h)) for _ in range(2)]
    for A,B in mats:
        for i in range(L):
            for j in range(R):
                shared=[f.gate(-1,x,y) for x,y in zip(A[i],B[j])]
                for s in shared:f.add(-Z[i][j],-s)
                f.add(Z[i][j],*shared)
        for X,Y,T in ((A,B,Z),(B,A,list(zip(*Z)))):
            for x in range(len(X)):
                for t in range(h):
                    f.add(X[x][t],*(f.gate(-1,z,row[t]) for z,row in zip(T[x],Y)))
    triple(f,k,mats[0][0],Z)
    triple(f,k,mats[1][1],list(zip(*Z)))
    for side in range(2):
        for U,V in zip(mats[0][side],mats[1][side]):f.same_count(U,V)
    start=time.monotonic(); sent=0; models=0; separated=set()
    with Solver(name='cadical195') as sol:
        while time.monotonic()-start<seconds:
            for c in f.cl[sent:]:sol.add_clause(c)
            sent=len(f.cl)
            sol.conf_budget(18000)
            res=sol.solve_limited()
            if res is None:continue
            if res is False:return 'excluded',models,len(separated),sol.accum_stats()['conflicts']
            pos={v for v in sol.get_model() if v>0}
            discrepancy=False
            for side in range(2):
                U,V=mats[0][side],mats[1][side]
                cnt=lambda M:Counter(sum(1<<i for i,row in enumerate(M) if row[t] in pos)
                                      for t in range(h))
                c1,c2=cnt(U),cnt(V)
                if c1==c2:continue
                discrepancy=True
                # Equal upper-set counts for all subsets are equivalent
                # to equal exact mask multiplicities by Mobius inversion.
                added=[]
                for mask in sorted(set(c1)|set(c2),key=int.bit_count):
                    def diff(m):
                        return sum(v for a,v in c1.items() if a&m==m)!=sum(
                                   v for a,v in c2.items() if a&m==m)
                    if not diff(mask):continue
                    for i in range(len(U)):
                        if mask>>i&1 and diff(mask^(1<<i)):mask^=1<<i
                    if (side,mask) in separated:continue
                    separated.add((side,mask));added.append(mask)
                    def indicators(M):
                        out=[]
                        for t in range(h):
                            W=[row[t] for i,row in enumerate(M) if mask>>i&1]
                            a=f.var()
                            for x in W:f.add(-a,x)
                            f.add(a,*(-x for x in W))
                            out.append(a)
                        return out
                    f.same_count(indicators(U),indicators(V))
                # Minimal nonzero multiplicity differences always give
                # some nonzero upper-set difference on the support.
                assert added
            if not discrepancy:
                return 'projected SAT',models,len(separated),sol.accum_stats()['conflicts']
            models+=1
    return 'unknown',models,len(separated),sol.accum_stats()['conflicts']

start=time.monotonic()
for k in (11,12):
    result={}
    for l,r in [(1,2),(2,2),(1,3),(2,3),(3,3),(1,4),(2,4)]:
        result[l,r]=check(k,l,r,16)
        print("k, end deficits, joint multiset status/models/cuts/conflicts",
              k,(l,r),result[l,r],flush=True)
    print("summary",k,dict(Counter(v[0] for v in result.values())),
          "elapsed",round(time.monotonic()-start,1),flush=True)
```
