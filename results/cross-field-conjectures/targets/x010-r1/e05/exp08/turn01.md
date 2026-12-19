```python
import os, tempfile, importlib.util
source = r'''
import itertools
import numpy as np
import sympy as sp
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

Q = sp.Rational
def geometry(r,k):
    z=Q(1,3); w=r*z/(r-2)+Q(k,r*r); b=Q(2,3)
    V=[(-1,-b),(w,-1),(1,-b),(1,b),(z,1),(-1,b)]
    V=[tuple(map(Q,x)) for x in V]
    X=list(V); labels=['V'+str(i) for i in range(6)]
    t=sp.Symbol('t')
    def put(x,label):
        x=tuple(sp.expand(v) for v in x)
        if x not in X: X.append(x); labels.append(label)
    for i,((a,b),(c,d)) in enumerate(zip(V,V[1:]+V[:1])):
        u=a+(c-a)*t; v=b+(d-b)*t
        pols=[('u',u),('v',v),('n',(d-b)*u-r*(c-a)*v)]
        pols += [('h'+str(j),(r-1)*u*v-r*h*v+l*u) for j,(h,l) in enumerate(V)]
        for label,expr in pols:
            f=sp.Poly(expr,t)
            if f.degree()<=0: continue
            for j,h in enumerate(sp.polys.polytools.real_roots(f)):
                if 0<h<1:
                    put((u.subs(t,h),v.subs(t,h)),f'E{i}{label}.{j}')
    n=len(X)
    put((z,-(Q(2,3)+(1+z)/(3*(1+w)))),'mateZ')
    put((w,Q(2,3)+(1-w)/(3*(1-z))),'mateW')
    return X,labels,n,w

class Model:
    def __init__(self,X,r):
        self.X=X; self.r=r; n=len(X); self.n=n
        xy=np.array(X,float); self.xy=xy
        edges=list(itertools.combinations(range(n),2)); self.edges=edges
        M=np.zeros((1+2*n,n+len(edges)))
        M[0,:n]=1
        for i,(u,v) in enumerate(xy):
            M[1+2*i:3+2*i,i]=[-u,-r*v]
        for j,(i,h) in enumerate(edges,n):
            d=xy[i]-xy[h]; M[1+2*i:3+2*i,j]=d; M[1+2*h:3+2*h,j]=-d
        self.M=csc_matrix(M); self.b=np.eye(1,len(M))[0]
        self.m=np.zeros((2,M.shape[1])); self.m[:,:n]=(xy**2).T
    def support(self,a,b):
        c=np.array([a,b],float)@self.m
        sol=linprog(-c,A_eq=self.M,b_eq=self.b,method='highs-ds',
            options={'primal_feasibility_tolerance':1e-10,'dual_feasibility_tolerance':1e-10})
        assert sol.success,sol.message
        return self.m@sol.x,sol
    def domination_margin(self,pt):
        from scipy.sparse import hstack,vstack
        sol=linprog(np.r_[np.zeros(self.M.shape[1]),-1],
           A_ub=np.c_[-self.m,[1,1]],b_ub=-pt,
           A_eq=hstack((self.M,csc_matrix((len(self.b),1)))),b_eq=self.b,
           bounds=[(0,None)]*self.M.shape[1]+[(None,None)],method='highs-ds',
           options={'primal_feasibility_tolerance':1e-10,'dual_feasibility_tolerance':1e-10})
        assert sol.success,sol.message
        return sol.x[-1]
    def frontier(self):
        left,_=self.support(0,1)
        right=np.array([1.,4/9])
        def rec(l,r,depth=0):
            if np.linalg.norm(r-l)<1e-11: return [r]
            d=np.array([l[1]-r[1],r[0]-l[0]])
            d/=max(abs(d))
            p,_=self.support(*d)
            if d@(p-l)<2e-12: return [l,r]
            assert depth<40
            return rec(l,p,depth+1)[:-1]+rec(p,r,depth+1)
        pts=rec(left,right)
        if len(pts)>1 and abs(pts[1][1]-pts[0][1])<1e-12: pts.pop(0)
        return pts
'''
fd,path=tempfile.mkstemp(prefix='collision_probe_',suffix='.py',dir='.')
with os.fdopen(fd,'w') as f: f.write(source)
print("helper:",os.path.abspath(path),flush=True)
spec=importlib.util.spec_from_file_location('cp_probe',path)
m=importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
import numpy as np
for k in (-1,0,1):
    X,labels,n,w=m.geometry(16,k)
    S=m.Model(X[:n],16); T=m.Model(X,16); pts=T.frontier()
    print('k,w,|S|,|T|:',k,w,n,len(X),'collision K:',16*m.Q(1,3)-14*w,flush=True)
    for i,p in enumerate(pts):
        normals=[]
        if i==0: normals.append(np.array([0.,1.]))
        if i==len(pts)-1: normals.append(np.array([1.,0.]))
        for j in (i-1,i+1):
            if 0<=j<len(pts):
                d=(pts[max(i,j)]-pts[min(i,j)])[[1,0]]*[-1,1]
                normals.append(d/np.linalg.norm(d))
        wt=sum(normals); q,sol=S.support(*wt)
        used=[labels[j] for j in range(n) if sol.x[j]>1e-9]
        print('  T vertex',p,'S margin %.4g'%S.domination_margin(p),
              'S support',used,'distance %.3g'%np.linalg.norm(q-p),flush=True)
```

