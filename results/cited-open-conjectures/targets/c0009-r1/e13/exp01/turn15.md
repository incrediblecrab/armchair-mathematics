```python
from functools import lru_cache
from collections import Counter
import time
from pysat.solvers import Solver

# Every profile with end deficits l,r has h=k-6+l+r disjoint blue
# transversals of the interior cliques. Indeed, after fewer than h
# vertex deletions, forward reach loses at most the deficit (including
# deletions) of each successive clique, so a transversal survives.
# Apply vertex Menger. Restrict both end-neighbor cliques to the h
# used vertices, retaining their ACTUAL orders. Now one permutation
# matches these two ordered h-sets. Unlike a cardinality-only track
# test, impose the exact red constraints on both ordered triples.
class CNF:
    def __init__(self):
        self.n=1
        self.cl=[[1]]
    def var(self):
        self.n+=1
        return self.n
    def add(self,*l):
        if 1 not in l:self.cl.append([v for v in l if v!=-1])
    def matrix(self,m,n):
        return [[self.var() for _ in range(n)] for _ in range(m)]
    def gate(self,x,y,z):
        if x==1 or y==z==1:return 1
        if y==-1 or z==-1 or y==-z or x in (y,z):return x
        if x==-1 and y==1:return z
        if x==-1 and (z==1 or y==z):return y
        t=self.var()
        self.add(-x,t);self.add(-y,-z,t);self.add(-t,x,y);self.add(-t,x,z)
        return t
    def exactly_one(self,W):
        self.add(*W)
        for i,x in enumerate(W):
            for y in W[:i]:self.add(-x,-y)

def triple(f,k,B,Z):
    l=len(B);h=len(B[0]);r=len(Z[0]);n=l+h+r
    g=[0]*l+[1]*h+[2]*r
    E={(x,l+u):B[x][u] for x in range(l) for u in range(h)}
    E.update({(x,n-1-y):Z[x][y] for x in range(l) for y in range(r)})
    @lru_cache(None)
    def path(i,j,s,rev):
        if j-i+1<s:return -1
        if s==1 or g[i]==g[j]:return 1
        red=-E.get((i,j),1)
        if rev:return f.gate(path(i+1,j,s,1),red,path(i,j-1,s-1,0))
        return f.gate(path(i,j-1,s,0),red,path(i+1,j,s-1,1))
    for v in range(n):
        f.add(-path(v,n-1,k+1,0));f.add(-path(0,v,k+1,1))
    path.cache_clear()
    # Short crossing prefixes whose remaining tail fits in one clique.
    short=set()
    def dfs(v,lo,hi,right,edges):
        need=k-len(edges)
        if hi-lo+1<need:return
        if sum(g[j]==g[v] for j in range(lo,hi+1))>=need:
            short.add(tuple(sorted(edges)))
            return
        if len(edges)>=5:return
        for y in range(lo,hi+1):
            e=E.get((min(y,v),max(y,v)))
            if e is None:continue
            a,b=(lo,y-1) if right else (y+1,hi)
            if b-a+1>=need-1:dfs(y,a,b,not right,edges+(e,))
    for v in range(n):
        dfs(v,v+1,n-1,True,())
        dfs(v,0,v-1,False,())
    f.cl.extend(sorted(short))

def build(k,l,r):
    L,R=k-l,k-r
    h=k-6+l+r
    f=CNF()
    Z=f.matrix(L,R)
    # X and Y index tracks in their order at the left. D indexes
    # precisely the same Y columns in their order at the right.
    X,Y,D=f.matrix(L,h),f.matrix(R,h),f.matrix(R,h)
    M=f.matrix(h,h)
    for W in M+list(zip(*M)):f.exactly_one(W)
    for i in range(h):
        for j in range(h):
            for y in range(R):
                f.add(-M[i][j],-Y[y][i],D[y][j])
                f.add(-M[i][j],Y[y][i],-D[y][j])
    for x in range(L):
        for y in range(R):
            shared=[f.gate(-1,a,b) for a,b in zip(X[x],Y[y])]
            for v in shared:f.add(-Z[x][y],-v)
            # If none of our retained tracks connects these endpoints,
            # this closing edge can be made blue in the projection.
            f.add(Z[x][y],*shared)
    # Enlarge each column rectangle maximally relative to Z. This
    # changes neither the closing matrix nor the matching; both triple
    # red constraints only improve. First enlarge Z as above, then
    # enlarge the rectangles without using any of the new blue pairs.
    for A,B,T in ((X,Y,Z),(Y,X,list(zip(*Z)))):
        for t in range(h):
            for i,row in enumerate(T):
                f.add(A[i][t],*(f.gate(-1,z,col[t]) for z,col in zip(row,B)))
    triple(f,k,X,Z)
    triple(f,k,D,list(zip(*Z)))
    return f,(X,D,Z,M)

old={(1,0,4,0,1),(1,0,2,0,3),(1,0,1,0,4),(1,0,1,1,3),
     (1,0,1,3,1),(1,0,0,0,5),(1,0,0,1,4),(1,0,0,2,3),
     (1,0,0,3,2),(1,0,0,4,1),(1,1,0,0,4),(2,0,0,0,4),
     (1,0,2,2,1),(1,0,3,0,2),(1,0,3,1,1)}
def profiles(b):
    def rec(n,t):
        if n==1:yield (t,);return
        for x in range(t+1):
            for d in rec(n-1,t-x):yield (x,)+d
    for z in rec(b,4):
        d=(z[0]+1,)+z[1:-1]+(z[-1]+1,)
        if d<=d[::-1]:yield d

start=time.monotonic()
for k in (11,12):
    result={};projected=[]
    for l,r in [(1,1),(1,2),(2,2),(1,3),(2,3),(3,3),(1,4),(2,4),(1,5)]:
        f,mat=build(k,l,r)
        with Solver(name='cadical195',bootstrap_with=f.cl) as sol:
            until=time.monotonic()+12
            ans=None
            while ans is None and time.monotonic()<until:
                sol.conf_budget(18000)
                ans=sol.solve_limited()
            result[l,r]=ans
            print(k,(l,r),"ordered matched tracks",ans,"conflicts",
                  sol.accum_stats()['conflicts'],flush=True)
            if ans and not projected:
                m={v for v in sol.get_model() if v>0}
                projected=[[sum(1<<j for j,z in enumerate(row) if z in m)
                            for row in A] for A in mat]
                print("PROJECTED ONLY: X,D,closing blue,matching row masks",
                      projected,flush=True)
    for b in (5,6,7):
        fresh=[];excluded=0
        for d in profiles(b):
            p=d[0],d[1],sum(d[2:-2]),d[-2],d[-1]
            prior=min(p,p[::-1]) in (old|({(3,0,0,0,3)} if k==11 else set()))
            new=result[tuple(sorted((d[0],d[-1])))] is False
            if new and not prior:fresh.append(d)
            excluded+=int(new or prior)
        print(k,b,"cumulative excluded",excluded,"of",len(list(profiles(b))),
              "new",len(fresh),"new b=5 list",fresh if b==5 else "-",flush=True)
print("elapsed",round(time.monotonic()-start,1),flush=True)
```
