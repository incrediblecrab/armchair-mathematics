```python
from functools import lru_cache
from collections import Counter
import time
from pysat.solvers import Solver

# Every ordered matching has the SAME distribution of terminal-column
# scores in both local orders. Also, on a track, X times Y is red.
# Thus for every s, the number of left columns with gain(X)>=s plus
# the number of right columns with |Y|>=k+1-s cannot exceed h.
# Add these order-statistic inequalities directly, not via a permutation.
class F:
    def __init__(self):
        self.n=1
        self.cl=[[1]]
    def var(self):
        self.n+=1
        return self.n
    def add(self,*c):
        if 1 not in c:self.cl.append([v for v in c if v!=-1])
    def gate(self,x,y,z):
        if x==1 or y==z==1:return 1
        if y==-1 or z==-1 or x in (y,z) or y==-z:return x
        if x==-1 and y==1:return z
        if x==-1 and (z==1 or y==z):return y
        t=self.var()
        self.add(-x,t);self.add(-y,-z,t);self.add(-t,x,y);self.add(-t,x,z)
        return t
    def mat(self,m,n):return [[self.var() for t in range(n)] for i in range(m)]
    @lru_cache(None)
    def card(self,W,s):
        if s<=0:return 1
        if s>len(W):return -1
        return self.gate(self.card(W[:-1],s),W[-1],self.card(W[:-1],s-1))
    @lru_cache(None)
    def gain(self,k,W,s):
        v=self.card(W,s)
        for t in range(1,min(k+1-s,len(W))+1):
            n=min(len(W),len(W)-k+2*t-1)
            if n>=t:v=self.gate(v,1,self.card(W[:n],t))
        return v
    def eqcount(self,W,V):
        for s in range(1,len(W)+1):
            x=self.card(tuple(W),s);y=self.card(tuple(V),s)
            self.add(-x,y);self.add(x,-y)

def build(k,l,r):
    L,R=k-l,k-r;h=k-6+l+r
    f=F()
    Z=f.mat(L,R)
    mats=[(f.mat(L,h),f.mat(R,h)) for _ in range(2)]
    if l==r:
        eq=1
        for i in range(L):
            for j in range(i+1,R):
                x,y=Z[i][j],Z[j][i]
                f.add(-eq,-x,y)
                t=f.var();f.add(-eq,x,y,t);f.add(-eq,-x,-y,t);eq=t
    @lru_cache(None)
    def pref(i,j,s,right):
        if s==0:return 1
        if min(i,j)<0:return -1
        if right:return f.gate(pref(i-1,j,s,1),-Z[i][j],pref(i,j-1,s-1,0))
        return f.gate(pref(i,j-1,s,0),-Z[i][j],pref(i-1,j,s-1,1))
    P=[[pref(i,R-1,s,0) for s in range(k+1)] for i in range(L)]
    Q=[[pref(L-1,j,s,1) for s in range(k+1)] for j in range(R)]
    for B,V in ((mats[0][0],P),(mats[1][1],Q)):
        n=len(B);m=n+h
        @lru_cache(None)
        def tail(i,j,s,rev):
            if j-i+1<s:return -1
            if s<=1 or j<n or i>=n:return 1
            red=-B[i][j-n]
            if rev:return f.gate(tail(i+1,j,s,1),red,tail(i,j-1,s-1,0))
            return f.gate(tail(i,j-1,s,0),red,tail(i+1,j,s-1,1))
        for i in range(m):
            f.add(-tail(i,m-1,k+1,0));f.add(-tail(0,i,k+1,1))
        for i in range(n):
            f.add(-V[i][k-n+i+1])
            for s in range(1,k+1):
                f.add(-V[i][s],-tail(i,m-1,k+1-s,0))
                f.add(-V[i][s],V[i][s-1])
            for u in range(h):f.add(-V[i][k-1-u],B[i][u])
            for j in range(i+1,n):
                for a,b in zip(B[i],B[j]):
                    f.add(-V[i][max(0,k-n+j-1)],a,b)
        tail.cache_clear()
    for A,B in mats:
        for i in range(L):
            for j in range(R):
                shared=[f.gate(-1,x,y) for x,y in zip(A[i],B[j])]
                f.add(Z[i][j],*shared)
                for s in shared:f.add(-Z[i][j],-s)
        for X,Y,T in ((A,B,Z),(B,A,list(zip(*Z)))):
            for u in range(h):
                W=tuple(row[u] for row in X);V=tuple(row[u] for row in Y)
                for s in range(1,len(V)+1):
                    f.add(-f.card(V,s),-f.gain(k,W,k+1-s))
                for i,row in enumerate(T):
                    f.add(X[i][u],*(f.gate(-1,z,col[u]) for z,col in zip(row,Y)))
    for side in range(2):
        for W,V in zip(mats[0][side],mats[1][side]):f.eqcount(W,V)
    X,Y=mats[0][0],mats[1][1]
    for A,B in ((X,Y),(Y,X)):
        for s in range(1,k+1):
            big=tuple(f.gain(k,col,s) for col in zip(*A))
            other=tuple(f.card(col,k+1-s) for col in zip(*B))
            for j in range(1,h+1):
                f.add(-f.card(big,j),-f.card(other,h+1-j))
    for i,W in enumerate(X):
        for j,V in enumerate(Y):
            for s in range(1,h+1):
                f.add(-Z[i][j],-f.card(tuple(W),s),-f.card(tuple(V),h+1-s))
    return f

def profiles(b):
    def rec(n,t):
        if n==1:yield (t,);return
        for i in range(t+1):
            for z in rec(n-1,t-i):yield (i,)+z
    for z in rec(b,4):
        d=(z[0]+1,)+z[1:-1]+(z[-1]+1,)
        if d<=d[::-1]:yield d

old={(1,0,4,0,1),(1,0,2,0,3),(1,0,1,0,4),(1,0,1,1,3),
     (1,0,1,3,1),(1,0,0,0,5),(1,0,0,1,4),(1,0,0,2,3),
     (1,0,0,3,2),(1,0,0,4,1),(1,1,0,0,4),(2,0,0,0,4),
     (1,0,2,2,1),(1,0,3,0,2),(1,0,3,1,1)}
def key(d):
    p=d[0],d[1],sum(d[2:-2]),d[-2],d[-1]
    return min(p,p[::-1])

start=time.monotonic()
for k in (11,12):
    previous=old|({(3,0,0,0,3)} if k==11 else set())
    def todo(b):
        return [d for d in profiles(b) if min(d[0],d[-1])>=2 and key(d) not in previous]
    pairs=sorted({tuple(sorted((d[0],d[-1]))) for d in todo(5)})
    print("k",k,"remaining before search",[(b,len(todo(b))) for b in (5,6,7)],flush=True)
    excluded=set()
    for l,r in pairs:
        f=build(k,l,r)
        with Solver(name='cadical195',bootstrap_with=f.cl) as sol:
            until=time.monotonic()+47
            ans=None
            while ans is None and time.monotonic()<until:
                sol.conf_budget(18000)
                ans=sol.solve_limited()
            print("k, end deficits, order-statistic projection, conflicts",k,(l,r),
                  ans,sol.accum_stats()['conflicts'],flush=True)
            if ans is False:excluded.add((l,r))
        F.card.cache_clear();F.gain.cache_clear()
    for b in (5,6,7):
        rem=[d for d in todo(b) if tuple(sorted((d[0],d[-1]))) not in excluded]
        print(k,b,"remaining profiles",len(rem),"/",len(list(profiles(b))),
              "deficits",rem if b==5 else "-",flush=True)
print("elapsed",round(time.monotonic()-start,1),flush=True)
```
