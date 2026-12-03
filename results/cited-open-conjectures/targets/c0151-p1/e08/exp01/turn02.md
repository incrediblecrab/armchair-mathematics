```python
import os
for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"
import itertools as it
import numpy as np
import networkx as nx

codes = ['I@UR|zeyW', 'IKNJlnYyW', 'IIe`}nj~?', 'I?LTMRo~w', 'I?LT]^u}W', 'IGL\\mrrzo', 'I@T|]ni{W', 'IKLT]Zr~?', 'IFHL]Zu}O', 'I@VfVe}vO', 'IHUuS~k{_', 'IB]leZRx_', 'I@R|uvi{W', 'I@VdUf|~_', 'I@Y]nfl}_', 'I@UmfZr~_', 'I@UmfVt~_', 'I@Um~Zr~?', 'I@UmfNx~_', 'I@UmfF|~_', 'I@U^F^u}_']
rng = np.random.default_rng(763021)
total = fails = u_over = 0
for g,code in enumerate(codes):
    A = nx.to_numpy_array(nx.from_graph6_bytes(code.encode()), dtype=np.int64)
    I,K = np.where(np.triu(A,1))
    row = [sum(1<<int(j) for j in np.flatnonzero(r)) for r in A]
    ind = [s for s in range(1024) if not any((s>>i)&1 and row[i]&s for i in range(10))]
    unions = {s|t for s in ind for t in ind}
    col = {s|t for s in unions for t in ind}
    cuts = [1023^s for s in col if not any((s|(1<<i)) in col for i in range(10) if not s>>i&1)]
    ci = [d for d in ind if (1023^d) in col]
    C = np.array([[(d>>int(i)|d>>int(k))&1 for i,k in zip(I,K)] for d in cuts], np.int64).T
    CI = np.array([[(d>>int(i)|d>>int(k))&1 for i,k in zip(I,K)] for d in ci], np.int64).reshape(-1,len(I)).T
    # Maximal complete tripartite supports, found as complete multipartite graphs
    # whose nonadjacency relation has exactly three equivalence classes.
    tri = {}
    for s in range(1024):
        parts = {s & ~row[i] for i in range(10) if s>>i&1}
        if len(parts)==3 and sum(t.bit_count() for t in parts)==s.bit_count():
            tri[s] = [list(i for i in range(10) if t>>i&1) for t in sorted(parts)]
    maximal = [p for s,p in tri.items() if not any((s|(1<<i)) in tri for i in range(10) if not s>>i&1)]
    W = [np.rint(np.exp(rng.uniform(0,np.log(800),(4096,10)))).astype(np.int64)]
    for p in maximal:
        N = 190
        w = np.rint(np.exp(rng.uniform(0,np.log(150),(N,10)))).astype(np.int64)
        heavies = rng.integers(210,850,(N,1)) * rng.uniform(.78,1.22,(N,3))
        for j,h in enumerate(p):
            frac = rng.dirichlet(np.full(len(h),.65),size=N)
            w[:,h] = np.maximum(1,np.rint(frac*heavies[:,j,None])).astype(np.int64)
        W.append(w)
    w = np.concatenate(W)
    w = w[(w.max(1)>4*w.min(1)) & ((np.diff(np.sort(w,axis=1),axis=1)!=0).sum(1)>=3)]
    n = w.sum(1)
    E = w[:,I]*w[:,K]
    m = E.sum(1)
    D = 4*n*n-12*m-6*(E@C).min(1)
    if len(ci):
        e = E@CI
        J = (4*n[:,None]**2)*(4*n[:,None]**2-12*m[:,None]-6*e)+81*e**2
        fail = (D<0) & (J.max(1)<0)
    else:
        fail = D<0
    z = np.sqrt(w/n[:,None])
    x = np.linalg.eigvalsh(A*z[:,:,None]*z[:,None,:])
    a = x[:,:-1]
    d3,d4,d5,d6 = [(a**k).sum(1) for k in range(3,7)]
    u0 = np.maximum(0,-d3/d4)
    det = d4*d6-d5*d5
    with np.errstate(divide="ignore",invalid="ignore"):
        u = (d4*d5-d6*d3)/det
        v = (d5*d3-d4*d4)/det
    inner = (det>0)&(u>0)&(v>0)
    u,v = np.where(inner,u,u0),np.where(inner,v,0)
    U = x[:,-1]**2 + (a**2*(1+u[:,None]*a+v[:,None]*a**2)**2).sum(1)
    total+=len(w); fails+=int(fail.sum()); u_over+=int((U>4/9+1e-12).sum())
    k = np.argmax(U)
    print(g,len(w),"Dfail",int((D<0).sum()),"DJfail",int(fail.sum()),"maxU",round(U[k],10),
          "maxU-DJfail", None if not fail.any() else round(U[fail].max(),10),
          "minD/n2",round((D/n**2).min(),8),flush=True)
    if fail.any():
        j = np.flatnonzero(fail)[np.argmax(U[fail])]
        print(" residual",w[j].tolist(),"D",D[j],"J",int(J[j].max()) if ci else None,
              "uv",u[j],v[j],"s+/n2",(np.maximum(x[j],0)**2).sum(),flush=True)
print("totals",total,fails,u_over)
```
