```python
import os
for k in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[k] = "1"
import numpy as np, networkx as nx
from scipy.optimize import minimize

codes = ['I@UR|zeyW','IKNJlnYyW','IIe`}nj~?','I?LTMRo~w','I?LT]^u}W','IGL\\mrrzo','I@T|]ni{W','IKLT]Zr~?','IFHL]Zu}O','I@VfVe}vO','IHUuS~k{_','IB]leZRx_','I@R|uvi{W','I@VdUf|~_','I@Y]nfl}_','I@UmfZr~_','I@UmfVt~_','I@Um~Zr~?','I@UmfNx~_','I@UmfF|~_','I@U^F^u}_']
rng = np.random.default_rng(349182)
def matrices(A):
    row = [sum(1<<int(j) for j in np.flatnonzero(r)) for r in A]
    ind = [s for s in range(1024) if not any((s>>i)&1 and row[i]&s for i in range(10))]
    col = {s|t for s in {a|b for a in ind for b in ind} for t in ind}
    cuts = [1023^s for s in col if not any((s|(1<<i)) in col for i in range(10) if not s>>i&1)]
    ci = [d for d in ind if 1023^d in col]
    C = []
    for d in cuts+ci:
        h = np.array([d>>i&1 for i in range(10)],int)
        C.append(A*np.maximum.outer(h,h))
    return np.array(C,float),len(cuts)
def uv(A,w):
    z=np.sqrt(w/w.sum())
    x=np.linalg.eigvalsh(A*np.outer(z,z))
    a=x[:-1]
    d,h,j,k=[sum(a**t) for t in range(3,7)]
    u,v=max(0,-d/h),0.
    if h*k-j*j>1e-22:
        b,c=np.linalg.solve([[h,j],[j,k]],[-d,-h])
        if min(b,c)>0: u,v=b,c
    return (x[-1]**2+sum(a*a*(1+u*a+v*a*a)**2), u,v,sum(np.maximum(0,x)**2))
for g,code in enumerate(codes):
    A=nx.to_numpy_array(nx.from_graph6_bytes(code.encode()))
    C,h=matrices(A)
    def values(w, jac=False):
        L=C@w
        e=(L@w)*.5
        a=A@w
        t=4-6*(w@a)-6*e
        t[h:]+=20.25*e[h:]**2
        if not jac: return t
        G=-12*a-6*L
        G[h:]+=40.5*e[h:,None]*L[h:]
        return G
    eq=dict(type="eq",fun=lambda x:sum(x[:10])-1,jac=lambda x:np.r_[np.ones(10),0])
    iq=dict(type="ineq",fun=lambda x:x[10]-values(x[:10]),
            jac=lambda x:np.column_stack((-values(x[:10],True),np.ones(len(C)))))
    lower=.0003
    best=(99,None); bestU=(-1,None); nres=0
    for i in range(100):
        w=rng.dirichlet(np.full(10,[.45,1.3,4][i%3]))
        res=minimize(lambda x:x[10],np.r_[w,values(w).max()],jac=lambda x:np.r_[np.zeros(10),1],
                     bounds=[(lower,1)]*10+[(-4,4)],constraints=[eq,iq],method="SLSQP",
                     options={"ftol":2e-11,"maxiter":85})
        w=np.maximum(lower,res.x[:10]); w=w/w.sum()
        w=np.maximum(1,np.rint(w*100000)).astype(int)
        # Break ties to test >=4 levels even when a constrained optimizer is symmetric.
        w=20*w+np.arange(10)
        D=values(w/w.sum()).max()
        if D<best[0]: best=D,w
        if D < -1e-8:
            nres+=1
            U=uv(A,w)[0]
            if U>bestU[0]:bestU=U,w
    print(g,"min max(D,J/4n²)/n²",round(best[0],10),"residuals",nres,
          "largest residual minU",round(bestU[0],10) if nres else None,flush=True)
    if nres:
        w=bestU[1]
        print("  w",w.tolist(),"DJ",values(w/w.sum()).max(),"U,u,v,s+",uv(A,w),flush=True)
```
