```python
from fractions import Fraction as Q
import numpy as np
from scipy.optimize import linprog

examples = [
    [[1,3,4,8],[1,4],[0,4,5,7]],
    [[1,4,7,8],[1,4,8],[0,3]],
    [[1,5,6,8],[0,2,4,8],[3]],
]
n = 9
V = range(n)
def rot(i,s): return i//3*3+(i+s)%3
def mat(A): return A - ((A@A>0) & (A==0)).astype(int)
def proj(i,j): return i//3*9+j//3*3+(j-i)%3
# B is cyclically equivariant: B[i,j] is variable proj(i,j).
E = np.eye(27,dtype=int)[[proj(i,j) for i in V for j in V]].reshape(n,n,27)
I = np.eye(n,dtype=int)
for rows in examples:
    A = np.zeros((n,n),dtype=int)
    for k,row in enumerate(rows):
        for s in range(3): A[3*k+s,[rot(j,s) for j in row]]=1
    M = mat(A)
    v,u=0,1
    w,=np.nonzero(A[v]*A[:,u])[0]
    def delta(H,u):
        N=A.copy()
        for i in H: N[i,u]=0
        return M-mat(N)
    base=[]
    def add(cons,coeff,rhs):
        cons.extend(zip(np.asarray(coeff).reshape(-1,27),
                        np.broadcast_to(rhs,np.asarray(coeff).shape[:-1]).flat))
    def tests(cons,D,i,u,full):
        C=np.einsum("k,kjq->jq",D[i],E)
        h=np.einsum("ikq,k->iq",E,D[:,u])
        add(cons,C,I[i])                   # tail i alone passes all column tests
        add(cons,h,I[u])                   # reverse head cut
        if full:
            add(cons,D.T@C,D[i])           # passes mixed test for EVERY beta >= 0
        else:
            add(cons,D[:,u]@C,D[i,u])      # only beta=e_u
    D=delta([v,w],u)
    tests(base,D,w,u,True)
    for i in (v,w): tests(base,delta([i],u),i,u,True)
    # Force the clean tail's coefficient drop to matter, at all cycle heads.
    add(base,-4*E[u,v],-3)
    print("orbit rows",rows,"w",w,"D column",D[:,u].tolist())
    for level in range(5):
        con=base.copy()
        if level>=1:
            for i,j in zip(*A.nonzero()):
                tests(con,delta([i],j),i,j,False)
        if level>=2:
            mb=np.einsum("ik,kjq->ijq",M,E)
            add(con,mb[v],I[v]); add(con,-mb[v],-I[v])
        if level>=3:
            bm=np.einsum("ikq,kj->ijq",E,M)
            add(con,bm[:,u],I[u]); add(con,-bm[:,u],-I[u])
        if level>=4:
            add(con,mb,I); add(con,-mb,-I)
        L=np.array([c for c,r in con]); R=np.array([r for c,r in con])
        res=linprog(np.ones(27),A_ub=-L,b_ub=-R,bounds=(0,None),method="highs")
        if not res.success:
            print("  level",level,"no solution reported (not an exact infeasibility check)")
            break
        x=[Q(float(t)).limit_denominator(10000) for t in res.x]
        assert min(x)>=0 and all(sum(int(t)*z for t,z in zip(c,x))>=int(r) for c,r in con)
        print("  level",level,"exact B orbit rows",
              [[str(t) for t in x[9*k:9*k+9]] for k in range(3)])
```
