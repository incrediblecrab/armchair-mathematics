```python
from functools import lru_cache
from collections import Counter
import time
from pysat.solvers import Solver

# Project every profile with the same end widths onto a single closing
# matrix Z. In a transversal of the interior cliques let u and v be the
# offsets in the two end-neighbor cliques, counted starting nearest the
# respective end. With h=k-sum(interior deficits), for each i+j=h-1
# there is such a transversal with u>=i and v>=j: delete i and j
# vertices at the respective near ends. Fewer than h deletions cannot
# kill all transversals, by the reachable/unreachable red clique bound.
#
# For each such window use fresh membership bits X,Y for the blue end
# neighbors of its transversal. X times Y must be red. A red prefix of
# p crossing edges ending at x followed by a red edge x-u can use all
# u lower-offset middle vertices as its tail. It can alternatively go
# u-x' for x'>x, and use the entire remaining tail of the end clique.
# Both obstructions are conditional on Z and use the very same X,Y.
class CNF:
    def __init__(self):
        self.n=1
        self.cl=[[1]]
    def var(self):
        self.n+=1
        return self.n
    def add(self,*l):
        if 1 not in l:self.cl.append([v for v in l if v!=-1])
    def gate(self,x,y,z):
        if x==1 or y==z==1:return 1
        if y==-1 or z==-1 or x in (y,z) or y==-z:return x
        if x==-1 and y==1:return z
        if x==-1 and (z==1 or y==z):return y
        t=self.var()
        self.add(-x,t);self.add(-y,-z,t);self.add(-t,x,y);self.add(-t,x,z)
        return t

def build(k,l,r):
    L,R=k-l,k-r
    h=k-6+l+r
    f=CNF()
    Z=[[f.var() for y in range(R)] for x in range(L)]
    @lru_cache(None)
    def pref(i,j,s,right):
        if s<=0:return 1
        if i<0 or j<0:return -1
        if right:return f.gate(pref(i-1,j,s,1),-Z[i][j],pref(i,j-1,s-1,0))
        return f.gate(pref(i,j-1,s,0),-Z[i][j],pref(i-1,j,s-1,1))
    P=[[pref(i,R-1,s,0) for s in range(k+1)] for i in range(L)]
    Q=[[pref(L-1,j,s,1) for s in range(k+1)] for j in range(R)]
    for V in (P,Q):
        for x,row in enumerate(V):
            f.add(-row[k-len(V)+1+x])

    def window_side(V,offset):
        n=len(V)
        X=[f.var() for _ in V]
        for x,row in enumerate(V):
            f.add(-row[max(0,k-offset-1)],X[x])
            for y in range(x+1,n):
                f.add(-row[max(0,k-n+y-1)],X[x],X[y])
        return X
    for i in range(h):
        X=window_side(P,i)
        Y=window_side(Q,h-1-i)
        for x in range(L):
            for y in range(R):
                f.add(-Z[x][y],-X[x],-Y[y])
    return f

def profiles(b):
    def gen(n,t):
        if n==1:yield (t,);return
        for i in range(t+1):
            for d in gen(n-1,t-i):yield (i,)+d
    for z in gen(b,4):
        d=(z[0]+1,)+z[1:-1]+(z[-1]+1,)
        if d<=d[::-1]:yield d

start=time.monotonic()
for k in (11,12):
    result={}
    for l,r in [(1,1),(1,2),(2,2),(1,3),(2,3),(3,3),(1,4),(2,4),(1,5)]:
        f=build(k,l,r)
        with Solver(name='cadical195',bootstrap_with=f.cl) as solver:
            solver.conf_budget(190000)
            res=solver.solve_limited()
            result[l,r]=res
            print(k,(l,r),"single-track windows",res,"conflicts",
                  solver.accum_stats()['conflicts'],flush=True)
    for b in (5,6,7):
        print(k,b,dict(Counter(str(result[tuple(sorted((d[0],d[-1])))])
                               for d in profiles(b))),"False=excluded",flush=True)
print("elapsed",round(time.monotonic()-start,1),flush=True)
```
