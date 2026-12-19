```python
from functools import lru_cache
from collections import Counter
import time
from pysat.solvers import Solver

# Test whether a full-width interior clique can be eliminated from a
# label instance. Its replacement interface is the Boolean product.
# A new bad path must use that interface. After an optional closing
# prefix of p edges, its remaining vertices lie in the two neighbors
# of the eliminated clique. Restrict to just those vertices: this
# leaves only their counts, orientation and p as parameters, rather
# than a separate instance for every embedding. If compression fails,
# retain the first local obstruction; it is NOT a Ramsey witness.
def test(k,p,L,R,rev):
    n=L+R
    order=[]
    lo,hi=0,n-1
    while lo<=hi:
        if bool(len(order)%2)==bool(rev):
            order.append(lo);lo+=1
        else:
            order.append(hi);hi-=1
    cross=[(min(i,j),max(i,j)-L) for i,j in zip(order,order[1:])
           if (i<L)!=(j<L)]
    if not cross:return None
    W=k
    top=1; cl=[[1]]
    def var():
        nonlocal top
        top+=1
        return top
    def add(*c):
        if 1 not in c:cl.append([v for v in c if v!=-1])
    def gate(x,y,z):
        if x==1 or y==z==1:return 1
        if y==-1 or z==-1 or x in (y,z) or y==-z:return x
        if x==-1 and y==1:return z
        if x==-1 and (z==1 or y==z):return y
        t=var()
        add(-x,t);add(-y,-z,t);add(-t,x,y);add(-t,x,z)
        return t
    A=[[var() for t in range(W)] for _ in range(L)]
    C=[[var() for j in range(R)] for t in range(W)]
    for i,j in cross:
        for t in range(W):add(-A[i][t],-C[t][j])
    for side,(a,b,M) in enumerate(((L,W,A),(W,R,C))):
        @lru_cache(None)
        def path(i,j,s,r):
            if j-i+1<s:return -1
            if s==1 or j<a or i>=a:return 1
            red=-M[i][j-a]
            if r:return gate(path(i+1,j,s,1),red,path(i,j-1,s-1,0))
            return gate(path(i,j-1,s,0),red,path(i+1,j,s-1,1))
        for t in range(a+b):
            add(-path(t,a+b-1,k+1,False));add(-path(0,t,k+1,True))
        if p and not rev and side==0:
            add(-path(0,a+b-1,k+1-p,False))
        if p and rev and side==1:
            add(-path(0,a+b-1,k+1-p,True))
        path.cache_clear()
    with Solver(name='cadical195',bootstrap_with=cl) as s:
        s.conf_budget(30000)
        ans=s.solve_limited()
        if ans:
            model={v for v in s.get_model() if v>0}
            return (tuple(sum((1<<t) for t,z in enumerate(row) if z in model) for row in A),
                    tuple(sum((1<<j) for j,z in enumerate(row) if z in model) for row in C))
        return 'UNSAT' if ans is False else 'unknown'

start=time.monotonic()
for k in (11,12):
    # Reflection interchanges L,R and the two orientations, so it
    # suffices to start the residual path at the least vertex.
    # If p>0, reflect the enclosing closing prefix at the same time.
    allresults={}
    for p in range(k):
        n=k+1-p
        out=[]
        for L in range(1,n):
            R=n-L
            res=test(k,p,L,R,False)
            out.append("SAT" if isinstance(res,tuple) else res)
            if isinstance(res,tuple) and not any("SAT" in v for v in allresults.values()) and out.count("SAT")==1:
                print("first noncompressible local template k,p,L,R",k,p,L,R,
                      "ordered blue row masks X-W and W-Y",res,flush=True)
        allresults[p]=out
        print("k,p",k,p,"L=1,...,k-p",out,flush=True)
    print("k",k,"local product obstruction status",dict(Counter(
          z for line in allresults.values() for z in line)),"elapsed",round(time.monotonic()-start,1),flush=True)
```
