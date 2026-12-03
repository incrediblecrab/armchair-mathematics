```python
from itertools import product
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint

def add(A,m):
    return [s | (((m>>i)&1)<<len(A)) for i,s in enumerate(A)] + [m]

for name,pins in [('empty',[42,64,164,146,137,0,2218]),
                  ('even',[42,85,242,489,0,184,1152])]:
    A=[(1<<((i-1)%6))|(1<<((i+1)%6)) for i in range(6)]
    for m in pins: A=add(A,m)
    zero=11 if name=='empty' else 10
    hub=12
    main=[i for i in range(13) if i not in (zero,hub)]
    # Seven copies of the private vertex and its connector. Connectors
    # form a clique and have identical neighborhoods on the main core.
    parts=main+list(range(13,27))
    sk={v:set() for v in parts}
    def edge(v,w):
        sk[v].add(w); sk[w].add(v)
    for i in main:
        for j in main:
            if j<i and A[i]>>j&1: edge(i,j)
    for k in range(7):
        h=13+2*k
        edge(h,h+1)
        for i in main:
            if A[hub]>>i&1: edge(i,h)
        for j in range(k): edge(h,13+2*j)
    forced={4,5}|({11} if name=='even' else set())
    for r,c in product(parts,repeat=2):
        if r!=c and sk[r] <= sk[c]|{c}:
            forced.add(c if r in sk[c] else r)
    # Main part i is a singleton or the complement of a cycle of size s_i.
    # Hub parts are C5; private parts are the join of C6 and complement(Cq).
    # Choose sizes to keep 0 a minimum-degree root. Only the integer witness,
    # not an optimization bound, will be used.
    n=len(main); d=2*n+1
    E=np.eye(d,dtype=int)
    def size(i):
        if i in main: return E[main.index(i)],0
        if i%2: return 0*E[0],5
        return E[-1],6
    def degree(i):
        if i in main:
            j=main.index(i); v=E[j]-2*E[n+j]; t=-1
        elif i%2: v=0*E[0]; t=2
        else: v=E[-1]; t=2
        for j in sk[i]:
            a,b=size(j); v=v+a; t+=b
        return v,t
    rows=[]; rhs=[]
    def ge(v,b): rows.append(v); rhs.append(b)
    a,b=degree(0)
    ge(a,11-b)
    for i in parts:
        v,t=degree(i); ge(v-a,b-t)
    for j in range(n):
        ge(E[j]-4*E[n+j],1)
        ge(24*E[n+j]-E[j],-1)
        if main[j] in forced: ge(E[n+j],1)
    res=milp(np.r_[np.ones(n),np.zeros(n),7],integrality=np.ones(d),
             bounds=Bounds([1]*n+[0]*n+[5],[25]*n+[1]*n+[25]),
             constraints=LinearConstraint(rows,rhs,np.inf))
    assert res.success
    x=np.rint(res.x).astype(int)
    assert np.all(np.array(rows)@x>=rhs)
    sizes=dict(zip(main,map(int,x[:n])))
    print(name,'main sizes',sizes,'private q',x[-1],
          'degrees',[(i,int(v@x+t)) for i in main+[13,14] for v,t in [degree(i)]],
          'order',sum(sizes.values())+7*(11+x[-1]),flush=True)
```
