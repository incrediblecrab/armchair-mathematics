```python
import os
for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"
import numpy as np
import networkx as nx
from scipy.optimize import minimize

codes = ['I@UR|zeyW','IKNJlnYyW','IIe`}nj~?','I?LTMRo~w','I?LT]^u}W','IGL\\mrrzo','I@T|]ni{W','IKLT]Zr~?','IFHL]Zu}O','I@VfVe}vO','IHUuS~k{_','IB]leZRx_','I@R|uvi{W','I@VdUf|~_','I@Y]nfl}_','I@UmfZr~_','I@UmfVt~_','I@Um~Zr~?','I@UmfNx~_','I@UmfF|~_','I@U^F^u}_']
rng = np.random.default_rng(676921)
for g,code in enumerate(codes):
    A = nx.to_numpy_array(nx.from_graph6_bytes(code.encode()),dtype=int)
    def fixed(w,grad=False):
        # x^T B^k x, x_i=sqrt(w_i), norm(x)=1 on the normalized simplex.
        M=A*w
        p=[np.eye(10),M]
        for k in range(2,5): p.append(p[-1]@M)
        z=[P.sum(1) for P in p]
        f=p[2].trace()+sum(c*(p[k].trace()-w@z[k]) for k,c in ((3,6),(4,9)))
        if not grad: return f
        df=2*(M@A).diagonal()
        for k,c in ((3,6),(4,9)):
            df+=c*(k*(p[k-1]@A).diagonal()-sum(z[j]*z[k-j] for j in range(k+1)))
        return -f,-df
    W=rng.dirichlet(np.full(10,.33),8000)
    z=np.sqrt(W)
    B=A*z[:,:,None]*z[:,None,:]
    b2=B@B
    obs=np.trace(b2,axis1=1,axis2=2)
    for k,H,c in ((3,b2@B,6),(4,b2@b2,9)):
        obs+=c*(np.trace(H,axis1=1,axis2=2)-np.einsum("ni,nij,nj->n",z,H,z))
    best=(-1,None)
    for w in W[np.argsort(obs)[-16:]]:
        sol=minimize(lambda x:fixed(x,True),w,jac=True,method="SLSQP",
                     bounds=[(0,1)]*10,constraints=[dict(type="eq",fun=lambda x:x.sum()-1,
                                                        jac=lambda x:np.ones(10))],
                     options={"ftol":1e-13,"maxiter":90})
        w=np.maximum(0,sol.x);w/=w.sum()
        f=fixed(w)
        if f>best[0]: best=f,w
    # Compare against 4/9 on an exact integer approximation, including
    # zero-weight boundary cells; no floating-point crossing is reported.
    w=np.maximum(1,np.rint(best[1]*10**6)).astype(int).astype(object)
    n=sum(w);M=A*w
    P=[np.eye(10,dtype=object),M]
    for k in range(2,5): P.append(P[-1]@M)
    den=9*n**5
    gap=4*n**5-9*P[2].trace()*n**3
    for k,c in ((3,6),(4,9)):
        gap-=9*c*(n*P[k].trace()-w@P[k].sum(1))*n**(4-k)
    print(g,"max fixed U upper bound",round(best[0],10),"on support",
          np.flatnonzero(best[1]>1e-5).tolist(),
          "exact sign of 4/9-upper",int(np.sign(gap)),flush=True)
    if g==0 or (gap<0 and g==6):
        print(" weights",w.tolist(),"cleared gap",gap,"denominator",den,flush=True)
```
