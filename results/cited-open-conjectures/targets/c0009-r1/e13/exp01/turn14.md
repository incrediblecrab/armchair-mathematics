```python
from functools import lru_cache
from itertools import combinations
from collections import Counter
import time
import numpy as np
from pysat.solvers import Solver

# Exact subfamily: on consecutive interior cliques, blue iff the
# difference of the original vertex indices is at least k. Terminal
# interfaces are initially unrestricted. In outside-in offsets u,v
# on the two end-neighbor cliques, their Boolean product is precisely
# u+v<h, h=k-sum(interior deficits). Each jump's minimum next offset
# (in increasing vertex order) is its current offset plus the deficit
# of the clique it leaves. This also proves sufficiency.
#
# A terminal row can now be saturated to all offsets >= its least
# blue offset: this does not change any reachable opposite endpoint.
# Offsets >=h can always be blue. Thus each end vertex needs only
# one cutoff in [0,h], and every terminal triple can discard the
# higher offsets (none is incident with a red crossing edge).
def build(k,l,r):
    L,R=k-l,k-r
    h=k-6+l+r
    top=1
    cl=[[1]]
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
    A=[[var() for _ in range(h)] for i in range(L)]
    C=[[var() for _ in range(h)] for i in range(R)]
    Z=[[var() for j in range(R)] for i in range(L)]
    for row in A+C:
        for x,y in zip(row,row[1:]):add(-x,y)
    for i in range(L):
        for j in range(R):
            for u in range(h):add(-Z[i][j],-A[i][u],-C[j][h-1-u])
    for B,T in ((A,Z),(C,list(zip(*Z)))):
        a=len(B);b=len(T[0]); n=a+h+b
        G=[0]*a+[1]*h+[2]*b
        E={(i,a+u):B[i][u] for i in range(a) for u in range(h)}
        E.update({(i,n-1-j):T[i][j] for i in range(a) for j in range(b)})
        @lru_cache(None)
        def path(i,j,s,rev):
            if j-i+1<s:return -1
            if s==1 or G[i]==G[j]:return 1
            red=-E.get((i,j),1)
            if rev:return gate(path(i+1,j,s,1),red,path(i,j-1,s-1,0))
            return gate(path(i,j-1,s,0),red,path(i+1,j,s-1,1))
        for i in range(n):
            add(-path(i,n-1,k+1,0));add(-path(0,i,k+1,1))
        path.cache_clear()
        short=set()
        def dfs(v,lo,hi,right,edges):
            need=k-len(edges)
            if hi-lo+1<need:return
            if sum(G[i]==G[v] for i in range(lo,hi+1))>=need:
                short.add(tuple(sorted(edges)))
                return
            if len(edges)>=5:return
            for y in range(lo,hi+1):
                e=E.get(tuple(sorted((v,y))))
                if e is None:continue
                l1,h1=(lo,y-1) if right else (y+1,hi)
                if h1-l1+1>=need-1:dfs(y,l1,h1,not right,edges+(e,))
        for i in range(n):
            dfs(i,i+1,n-1,True,())
            dfs(i,0,i-1,False,())
        cl.extend(short)
    return cl,A,C

def certificate(k,l,r,a,c):
    h=k-6+l+r
    w=(k-l,k,h,k,k-r); b=len(w)
    blocks=[]; g=[];loc=[]
    for j,t in enumerate(w):
        blocks.append(tuple(range(len(g),len(g)+t)))
        loc.extend(range(t));g.extend([j]*t)
    n=len(g); B=np.zeros((n,n),dtype=object)
    for x,y in combinations(range(n),2):
        i,j=g[x],g[y]
        if i==j:z=False
        elif (i,j)==(0,b-1):z=a[loc[x]]+c[w[-1]-1-loc[y]]>=h
        elif j!=i+1:z=True
        elif i==0:z=loc[y]>=a[loc[x]]
        elif j==b-1:z=w[i]-1-loc[x]>=c[w[j]-1-loc[y]]
        else:z=y-x>=k
        B[x,y]=int(z)
    q=min(range(1,b-1),key=w.__getitem__)
    M=[0]*n
    for t,v in enumerate(blocks[q]):M[v]=1<<t
    for i in sorted((i for i in range(b) if i!=q),key=lambda i:abs(i-q)):
        near=i+(1 if i<q else -1)
        for v in blocks[i]:
            for u in blocks[near]:
                if B[min(u,v),max(u,v)]:M[v]|=M[u]
    for x,y in combinations(range(n),2):
        i,j=g[x],g[y]
        if i==j:z=False
        elif (i,j)==(0,b-1):z=not(M[x]&M[y])
        elif j!=i+1:z=True
        elif j<=q:z=not(M[y]&~M[x])
        else:z=not(M[x]&~M[y])
        B[x,y]=int(z)
    D={(x,y):1-B[x,y] for x,y in combinations(range(n),2)}
    F=D.copy()
    for _ in range(3,k+2):
        D,F=({(x,y):(1-B[x,y])*sum(F[t,y] for t in range(x+1,y)) for x,y in D},
             {(x,y):(1-B[x,y])*sum(D[x,t] for t in range(x+1,y)) for x,y in F})
    P=np.linalg.matrix_power(B,b-1)
    ct=(sum(D.values()),sum(F.values()),int(np.sum(B*P)),int(np.sum(P)))
    print("CANDIDATE a,b,widths,pivot,ordered masks,counts",k+1,b,w,q,
          [[M[x] for x in block] for block in blocks],ct,flush=True)
    assert ct[:3]==(0,0,0)

start=time.monotonic()
for k in (11,12):
    ctr=Counter()
    for l,r in [(1,1),(1,2),(2,2),(1,3),(2,3),(3,3),(1,4),(2,4),(1,5)]:
        cl,A,C=build(k,l,r)
        with Solver(name='cadical195',bootstrap_with=cl) as s:
            s.conf_budget(220000)
            ans=s.solve_limited()
            ctr[str(ans)]+=1
            print(k,(l,r),"fixed-span interiors / unrestricted terminal rows",
                  ans,"conflicts",s.accum_stats()['conflicts'],flush=True)
            if ans:
                pos={z for z in s.get_model() if z>0}
                cut=lambda row:next((u for u,z in enumerate(row) if z in pos),len(row))
                certificate(k,l,r,list(map(cut,A)),list(map(cut,C)))
                raise SystemExit
    print("k",k,dict(ctr),"elapsed",round(time.monotonic()-start,1),flush=True)
```
