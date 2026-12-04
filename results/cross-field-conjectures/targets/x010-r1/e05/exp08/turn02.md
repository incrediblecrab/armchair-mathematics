```python
import os, glob, tempfile, importlib.util
src = r'''
import glob, importlib.util
spec=importlib.util.spec_from_file_location('cp_probe',glob.glob('collision_probe_*.py')[0])
cp=importlib.util.module_from_spec(spec); spec.loader.exec_module(cp)
import numpy as np
from scipy.optimize import linprog
import sympy as sp

def getcase(r,k):
    X,L,n,w=cp.geometry(r,k)
    M=cp.Model(X,r); S=cp.Model(X[:n],r)
    pts=M.frontier()
    prim=[]
    for i,pt in enumerate(pts):
        ds=[]
        if i==0: ds.append(np.array([0.,1.]))
        if i==len(pts)-1: ds.append(np.array([1.,0.]))
        for j in (i-1,i+1):
            if 0<=j<len(pts):
                d=(pts[max(i,j)]-pts[min(i,j)])[[1,0]]*[-1,1]
                ds.append(d/np.linalg.norm(d))
        q,sol=S.support(*sum(ds))
        p=np.flatnonzero(sol.x[:n]>1e-10).tolist()
        e=[ij for ij,val in zip(S.edges,sol.x[n:]) if val>1e-10]
        prim.append((p,e))
    return X,L,n,w,M,pts,prim

def boundary(X,L):
    order=[]
    for i in range(6):
        order.append(i)
        group=[j for j,s in enumerate(L) if s.startswith('E%d'%i) or
               (i==0 and s=='mateZ') or (i==3 and s=='mateW')]
        d=np.asarray(X[(i+1)%6],float)-np.asarray(X[i],float)
        order+=sorted(group,key=lambda j:float(np.asarray(X[j],float)@d))
    assert sorted(order)==list(range(len(X)))
    return order

def hinges(X,L,r,pivots):
    xy=np.array(X,float); u,v=xy.T
    order=boundary(X,L)
    H=[]; names=[]
    for h in pivots:
        t=order.index(h); seq=order[t+1:]+order[:t]
        K=(r-1)*u*v-r*u[h]*v+v[h]*u
        for cut in range(1,len(seq)):
            values=np.zeros(len(u)); values[seq[cut:]]=K[seq[cut:]]
            if np.max(np.abs(values))>1e-15:
                H.append(values); names.append((h,seq[cut]))
    return np.column_stack((u,v,u*v,*H)),names

def hdual(X,L,r,pts):
    xy=np.array(X,float); u,v=xy.T
    for i,p in enumerate(pts):
        d=(np.array([0.,1.]) if i==0 else (p-pts[i-1])[[1,0]]*[-1,1])
        d=d/max(d); val=d@p
        for piv in [range(6),range(len(X))]:
            H,names=hinges(X,L,r,piv)
            # Fix the candidate bound and minimize total positive hinge strength.
            cost=np.r_[np.zeros(3),np.ones(len(names))]
            sol=linprog(cost,A_ub=H,b_ub=val-d[0]*u*u-d[1]*v*v,
                 bounds=[(None,None)]*3+[(0,None)]*len(names),method='highs-ds',
                 options={'primal_feasibility_tolerance':1e-10,'dual_feasibility_tolerance':1e-10})
            if sol.success: break
        if not sol.success:
            yield None; continue
        js=np.flatnonzero(sol.x[3:]>1e-9)
        act=np.flatnonzero(sol.ineqlin.residual<1e-9).tolist()
        yield ([names[j] for j in js],act,sol.x[:3],sol.x[3:][js])
'''
fd,path=tempfile.mkstemp(prefix='collision_hinges_',suffix='.py',dir='.')
with os.fdopen(fd,'w') as f: f.write(src)
spec=importlib.util.spec_from_file_location('hh',path)
hh=importlib.util.module_from_spec(spec); spec.loader.exec_module(hh)
for k in [-1,0,1]:
    X,L,n,w,M,pts,prim=hh.getcase(16,k)
    print('k',k,'order',[(j,L[j]) for j in hh.boundary(X,L)],flush=True)
    for (p,e),h in zip(prim,hh.hdual(X,L,16,pts)):
        print('primal',p,e,'dual',(h[:2] if h else h),flush=True)
```
