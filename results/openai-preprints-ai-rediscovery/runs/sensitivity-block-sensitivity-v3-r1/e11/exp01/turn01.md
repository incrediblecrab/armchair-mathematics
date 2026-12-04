```python
from pathlib import Path
src = r'''
from collections import Counter
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

def profiles(n, lo=2):
    if n==0:
        yield ()
    for k in range(lo,n+1):
        if k==2 or k%2:
            for rem in profiles(n-k,k):
                yield (k,)+rem

def chart(a, pr, R):
    # Cell = number of marked singletons on, followed by (single,edge)
    # counts in each family of equal components. Other local states omitted.
    fam=list(sorted(Counter(pr).items()))
    zero=(0,)*(1+2*len(fam))
    states=[zero]; seen={zero:0}; edges=[]; pins={0:0}
    for i,x in enumerate(states):
        s=x[0]; w=s+sum(x[1::2])+2*sum(x[2::2])
        if w==1: pins[i]=int(s==1)
        if w==2 and sum(x[2::2])==1: pins[i]=1
        if w==R: continue
        def add(y,up,down):
            y=tuple(y)
            if y not in seen:
                seen[y]=len(states); states.append(y)
            edges.append((i,seen[y],up,down))
        if s<a: add((s+1,)+x[1:],a-s,s+1)
        for k,(L,m) in enumerate(fam):
            j=1+2*k; b,c=x[j:j+2]
            if b+c<m:
                y=list(x); y[j]+=1
                add(y,(m-b-c)*L,b+1)
            if b:
                y=list(x); y[j]-=1; y[j+1]+=1
                add(y,b*(1 if L==2 else 2),2*(c+1))
    return states,edges,pins

def matrices(chart):
    states,edges,pins=chart; n=len(states); m=len(edges)
    rows=[]; cols=[]; vals=[]
    def term(r,c,t):
        rows.append(r); cols.append(c); vals.append(t)
    for i in range(n):
        term(2*i,i,-4); term(2*i+1,i,4)
    for k,(i,j,u,v) in enumerate(edges):
        z=n+k
        for h,l,deg in ((i,j,u),(j,i,v)):
            term(2*h,h,deg); term(2*h,z,-deg)
            term(2*h+1,l,deg); term(2*h+1,z,-deg)
        for h,r in ((i,2*(n+k)),(j,2*(n+k)+1)):
            term(r,z,1); term(r,h,-1)
    A=coo_matrix((vals,(rows,cols)),shape=(2*(n+m),n+m)).tocsr()
    b=np.zeros(2*(n+m)); b[1:2*n:2]=4
    bounds=[(pins[i],pins[i]) if i in pins else (0,1) for i in range(n+m)]
    return A,b,bounds
def infeas(a,pr,R):
    A,b,bounds=matrices(chart(a,pr,R))
    res=linprog(np.zeros(A.shape[1]),A_ub=A,b_ub=b,bounds=bounds,method='highs')
    assert res.status in (0,2),res.message
    return res.status==2
def allpr(a):
    t={1:28,2:23,3:18}[a]
    return list(profiles(t))+([(2,)*((t+1)//2)] if t%2 else [])
'''
Path('s4_pair_orbit.py').write_text(src)
exec(src)
for a in [3,2,1]:
    ps=allpr(a)
    print("a",a,"initial",len(ps),flush=True)
    for R in [2,3,4]:
        ps=[p for p in ps if not infeas(a,p,R)]
        print("radius",R,"survive",len(ps),"first",ps[:3],flush=True)
```

