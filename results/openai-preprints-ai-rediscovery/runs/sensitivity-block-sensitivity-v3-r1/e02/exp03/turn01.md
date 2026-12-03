```python
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# Keep all orbit vertices with at most H full pairs. Drop edges leaving them.
# (a,b) has a singly occupied pairs and b fully occupied ones.
def pairLP(m,s,H,profile=False):
    V=[(a,b) for b in range(min(m,H)+1) for a in range(m-b+1)]
    idx={v:i for i,v in enumerate(V)}
    R=[]; C=[]; D=[]; rhs=[]
    def row(terms,y):
        i=len(rhs); rhs.append(y)
        for j,d in terms:
            R.append(i); C.append(j); D.append(d)
    outgoing=[[] for v in V]; incoming=[[] for v in V]
    k=len(V)
    def edge(i,j,t,u):
        nonlocal k
        # z >= (p_j-p_i)_+. At i it costs t*z of the color-0
        # budget, and at j it costs u*z of the color-1 budget.
        for x,y,n,l in [(i,j,t,u),(j,i,u,t)]:
            row([(y,1),(x,-1),(k,-1)],0)
            outgoing[x].append((k,n)); incoming[y].append((k,l))
            k+=1
    for i,(a,b) in enumerate(V):
        if a+b<m: edge(i,idx[a+1,b],2*(m-a-b),a+1)
        if a and b<min(m,H): edge(i,idx[a-1,b+1],a,2*(b+1))
    for i in range(len(V)):
        row(outgoing[i]+[(i,s)],s)
        row(incoming[i]+[(i,-s)],0)
    A=coo_matrix((D,(R,C)),shape=(len(rhs),k)).tocsr()
    bounds=[(0,1)]*k
    for v,p in [((0,0),0),((1,0),0),((0,1),1)]: bounds[idx[v]]=(p,p)
    res=linprog(np.zeros(k),A_ub=A,b_ub=rhs,bounds=bounds,method='highs')
    assert res.status in (0,2),res.message
    if profile and res.success:
        return [[round(res.x[idx[a,b]],4) for a in range(m-b+1)] for b in range(min(m,H)+1)]
    return res.success

for s in range(2,11):
    values=[]
    for H in ([1,2,1000] if s<=6 else [1,2]):
        # Restriction to fewer pairs preserves feasibility.
        lo,hi=1,2*s*s+1
        while pairLP(hi,s,H): hi*=2
        while hi-lo>1:
            mid=(hi+lo)//2
            if pairLP(mid,s,H): lo=mid
            else: hi=mid
        values.append((H,lo))
    print("s",s,"largest edge-feasible m:",values,flush=True)
print("example s=3,m=6:",pairLP(6,3,6,True))
```
