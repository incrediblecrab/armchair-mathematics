```python
import numpy as np
import sympy as sp
from scipy.optimize import linprog
from itertools import combinations
Q=sp.Rational
z=sp.symbols("z",real=True)
cases=[
("5/8 23/12 2/3 25/24",80),
("1/12 43/24 7/24 1",80),
("1 29/12 17/24 31/24",16),
("23/24 37/12 17/24 37/24",32),
("1/6 5/3 5/8 1",16),
("1/8 41/24 3/8 13/12",16),
("11/12 23/12 7/24 11/12",Q(3,2))]
for inp,r in cases:
    E=list(map(Q,inp.split()))
    hubs=[(w-1,k*w-2) for k,Z in zip((1,3),(E[:2],E[2:])) for w in Z]
    specs=[]
    for k,(l,h) in zip((1,3),(E[:2],E[2:])):
        tags={}
        def add(w,name):
            if l<=w<=h:
                tags.setdefault(w,[]).append(name)
        add(l,"lo"); add(h,"hi"); add(Q(1),"u0"); add(Q(2,k),"v0")
        add(Q(2*r-k,k*(r-1)),"tan")
        for j,(U,V) in enumerate(hubs):
            for w in sp.solve(r*(z-1-U)*(k*z-2)-(z-1)*(k*z-2-V),z):
                if w.is_real: add(w,"h"+str(j))
        specs.append(sorted(tags.items(),key=lambda item:float(item[0])))
    K=[(k,w,names) for k,tag in zip((1,3),specs) for w,names in tag]
    X=[(w-1,k*w-2) for k,w,_ in K]
    XX=np.array(X,float); n=len(X); N=len(specs[0])
    es=[(i,i+1) for i in range(n-1) if i!=N-1]+[(i,j) for i in range(N) for j in range(N,n)]
    M=np.zeros((2*n+1,n+len(es))); M[-1,:n]=1
    for i,(u,v) in enumerate(XX): M[2*i:2*i+2,i]=[-u,-r*v]
    for j,(i,h) in enumerate(es):
        M[2*i:2*i+2,n+j]=XX[i]-XX[h]
        M[2*h:2*h+2,n+j]=XX[h]-XX[i]
    print("\nE,r",inp,r)
    for sg in (-1,1):
        obj=np.r_[sg*XX[:,0]**2,np.zeros(len(es))]
        res=linprog(obj,A_eq=M,b_eq=np.r_[np.zeros(2*n),1.],method="highs-ds",
                    options={"primal_feasibility_tolerance":1e-9,"dual_feasibility_tolerance":1e-9})
        if not res.success:
            print(res.message); continue
        ix=[i for i in range(n) if res.x[i]>1e-9]
        # Eliminate any massless same-rail relays, by exact geometry (collapsing
        # a series of collinear cables). Print geometric support and topology.
        graph={i:set() for i in range(n)}
        for j,(i,h) in enumerate(es):
            if res.x[n+j]>1e-9:
                graph[i].add(h);graph[h].add(i)
        for i in range(n):
            if i in ix:continue
            for a,b in combinations(graph[i],2):
                graph[a].add(b); graph[b].add(a)
            for a in list(graph[i]):graph[a].discard(i)
            graph[i]=set()
        print(("max" if sg==-1 else "min"),sg*res.fun,
              "sites",[(i,k,str(w),"/".join(names)) for i,(k,w,names) in enumerate(K) if i in ix],
              "edges",[(i,j) for i in ix for j in sorted(graph[i]) if i<j])
```
