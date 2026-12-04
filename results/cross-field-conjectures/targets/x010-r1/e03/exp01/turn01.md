```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="sigma_frontier_", dir=".")).resolve()
src = r'''
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"
import itertools, math, time
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from scipy.spatial import ConvexHull, QhullError

def cross(x,y):
    return x[0]*y[1]-x[1]*y[0]

def dictionary(V,r):
    # Compute leaf polynomials in the side parameter with integer coefficients.
    m,n=r.numerator,r.denominator
    pts=[]
    def add(x):
        if not any(max(abs(x[k]-y[k]) for k in (0,1))<2e-10 for y in pts):
            pts.append(tuple(x))
    for a,b in zip(V,V[1:]+V[:1]):
        u,v=a
        d,e=b[0]-u,b[1]-v
        add(a)
        def root(t):
            if 0<t<1:
                add((u+t*d,v+t*e))
        for c,h in ((u,d),(v,e),(n*e*u-m*d*v,(n-m)*d*e)):
            if h: root(-c/h)
        for h,k in V:
            A=(m-n)*d*e
            B=(m-n)*(u*e+d*v)-m*h*e+n*k*d
            C=(m-n)*u*v-m*h*v+n*k*u
            if not A:
                if B: root(-C/B)
            elif C==0: root(-B/A)
            elif A+B+C==0: root(C/A)
            else:
                D=B*B-4*A*C
                if D==0: root(-B/(2*A))
                if D>0:
                    q=-0.5*(B+math.copysign(math.sqrt(D),B))
                    root(q/A)
                    root(C/q)
    return pts

def extras(V,den=6):
    pts=[]
    for a,b in zip(V,V[1:]+V[:1]):
        for k in range(1,den):
            pts.append(tuple(F((den-k)*x+k*y,den) for x,y in zip(a,b)))
        pts.extend([tuple(F(x+y,3) for x,y in zip(a,b)),
                    tuple(F(3*x,4) for x in a)])
    pts.append((F(0),F(0)))
    return pts

class Model:
    def __init__(self,X,r):
        self.X=x=np.asarray(X,dtype=float)
        self.n=N=len(x)
        i,j=self.edges=np.triu_indices(N,1)
        E=len(i)
        z=np.arange(N)
        col=N+np.arange(E)
        rows=[2*z,2*z+1,np.full(N,2*N)]
        cols=[z,z,z]
        vals=[-x[:,0],-float(r)*x[:,1],np.ones(N)]
        for k in range(2):
            diff=x[i,k]-x[j,k]
            rows.extend([2*i+k,2*j+k])
            cols.extend([col,col])
            vals.extend([diff,-diff])
        self.M=coo_matrix((np.concatenate(vals),(np.concatenate(rows),np.concatenate(cols))),
                          shape=(2*N+1,N+E)).tocsc()
        self.b=np.r_[np.zeros(2*N),1.]
        self.c=np.zeros(N+E)
        self.sq=x*x
    def support(self,w):
        w=np.asarray(w,dtype=float)
        self.c[:self.n]=-self.sq@w
        z=linprog(self.c,A_eq=self.M,b_eq=self.b,method='highs-ds',
                  options={'primal_feasibility_tolerance':1e-9,'dual_feasibility_tolerance':1e-9})
        if not z.success:
            raise ArithmeticError((z.status,z.message))
        return z.x[:self.n]@self.sq,z

def frontier(M):
    cache={}
    def at(w):
        key=tuple(w)
        if key not in cache: cache[key]=M.support(w)[0]
        return cache[key]
    p=at((0,1)); q=at((1,0))
    todo=[(p,q)]
    normals=[(0.,1.),(1.,0.)]
    while todo:
        p,q=todo.pop()
        w=np.array([p[1]-q[1],q[0]-p[0]])
        if np.min(w)<1e-9: continue
        w/=sum(w)
        if len(cache)>150: raise ArithmeticError("frontier recursion")
        s=at(w)
        if w@(s-(p+q)/2)>3e-9:
            todo.extend(((p,s),(s,q)))
        else:
            normals.append(tuple(w))
    return [(w,at(w)) for w in normals]

def screen(V,r,den=6):
    S=dictionary(V,r)
    X=list(S)
    for x in extras(V,den):
        y=tuple(map(float,x))
        if not any(max(abs(y[k]-s[k]) for k in (0,1))<2e-10 for s in X):
            X.append(y)
    scale=np.max(np.abs(V),axis=0)
    M=Model(np.array(S)/scale,r)
    T=Model(np.array(X)/scale,r)
    normals=frontier(M)
    best=None
    for w,p in normals:
        q,z=T.support(w)
        gap=np.dot(w,q-p)
        if best is None or gap>best[0]:
            best=(gap,w,p,q,np.where(z.x[:T.n]>1e-8)[0].tolist())
    return best,len(normals),len(S),len(X)

def polygon(rng,idx):
    while True:
        n=3+idx%2
        if idx%5 in (0,1):
            # Two truncated slanted rails; asymmetric endpoints on both rails.
            k=int(rng.choice([-3,-2,-1,1,2,3]))
            a,b=-int(rng.integers(1,7)),int(rng.integers(1,7))
            c,d=sorted(map(int,rng.choice(np.arange(-7,8),2,replace=False)))
            H=int(rng.integers(1,7)); L=int(rng.integers(1,7))
            pts=[(a,k*a+H),(b,k*b+H),(c,k*c-L)]
            if n==4: pts.append((d,k*d-L+int(rng.integers(-2,3))))
        else:
            pts=[tuple(map(int,p)) for p in rng.integers(-6,7,(n,2))]
        try: hull=ConvexHull(pts)
        except QhullError: continue
        if len(hull.vertices)!=n: continue
        V=[pts[i] for i in hull.vertices]
        if all(cross(x,y)>0 for x,y in zip(V,V[1:]+V[:1])): return V

def run(seed,seconds,den=6):
    rng=np.random.default_rng(seed)
    rates=list(map(F,["6/5","3/2","2","5/2","3","4","5","7","12","24"]))
    t=time.monotonic(); idx=norm=fail=0; hits=[]; top=None
    while time.monotonic()-t<seconds and len(hits)<8:
        V=polygon(rng,idx)
        r=rates[int(rng.integers(len(rates)))]
        idx+=1
        try: best,count,ns,nx=screen(V,r,den)
        except ArithmeticError:
            fail+=1
            continue
        norm+=count
        gap,w,p,q,supp=best
        rec=(float(gap),V,str(r),tuple(map(float,w)),list(map(float,p)),list(map(float,q)),supp,ns,nx)
        if top is None or gap>top[0]: top=rec
        if gap>3e-7: hits.append(rec)
    print("instances,failed,normals:",idx,fail,norm,"elapsed",round(time.monotonic()-t,1))
    print("hits (scaled coordinates):")
    for h in sorted(hits,reverse=True): print(h)
    if not hits: print("largest numerical difference:",top)
'''
(work/"screen.py").write_text(src)
print("work:",work,flush=True)
exec(compile(src,str(work/"screen.py"),"exec"))
run(901472,205)
```
