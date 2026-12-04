```python
import os
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"): os.environ[k]="1"
import numpy as np, math, time, itertools
from fractions import Fraction as F
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from scipy.spatial import ConvexHull,QhullError

def det(x,y): return x[0]*y[1]-x[1]*y[0]

def roots(a,b,c):
    if not a: return [-c/b] if b else []
    if not c: return [0,-b/a]
    if abs(a+b+c)<1e-13: return [1,c/a]
    D=b*b-4*a*c
    if D<0: return []
    if not D: return [-b/(2*a)]
    q=-.5*(b+math.copysign(math.sqrt(D),b))
    return [q/a,c/q]

def sites(V,r,mode,den=6):
    V=np.array(V,dtype=float); R=float(r); rate=np.array([1,R])
    sides=list(zip(V,np.roll(V,-1,axis=0)-V))
    S=[]; extra=[]; samples=[]; special=[]
    def add(L,x):
        if not any(max(abs(x[0]-y[0]),abs(x[1]-y[1]))<2e-8 for y in L):
            L.append(x)
    for a,d in sides:
        add(S,a)
        for c,h in ((a[0],d[0]),(a[1],d[1]),(det(d,a*rate),det(d,d*rate))):
            if h and 0<(t:=-c/h)<1:
                x=a+t*d; add(S,x); add(special,x)
        for i in range(1,den):
            add(samples,a+i/den*d)
        for x in (a*.75,(2*a+d)/3): add(extra,x)
    def leaves(h,L,physical):
        for a,d in sides:
            for t in roots(det(d,d*rate),det(d,a*rate)+det(a-h,d*rate),det(a-h,a*rate)):
                if 1e-10<t<1-1e-10:
                    x=a+t*d
                    if not physical or (x-h)@(x*rate)>0: add(L,x)
    for h in V: leaves(h,S,False)
    def cut(a,d,b,e):
        c=det(d,e)
        if abs(c)<1e-12: return None
        return det(b-a,e)/c,det(b-a,d)/c
    def hubs(x):
        for a,d in sides:
            z=cut(x,-rate*x,a,d)
            if z and z[0]>1e-8 and 1e-9<z[1]<1-1e-9: add(extra,a+z[1]*d)
    for x in samples: add(extra,x)
    if mode==0:
        for x in samples+special: hubs(x)
        for x in special: leaves(x,extra,True)
    if mode==1:
        for x in samples+special: leaves(x,extra,True)
        for x in special: hubs(x)
    if mode==2:
        for x,y in itertools.combinations(samples+special,2):
            z=cut(x,-rate*x,y,-rate*y)
            if not z or min(z)<1e-8: continue
            h=x-z[0]*rate*x
            if all(det(d,h-a)>1e-8 for a,d in sides): add(extra,h)
    if mode==3:
        for a,d in sides:
            ts=sorted(set([0.,1.]+[round((x-a)@d/(d@d),12) for x in S
                                     if abs(det(x-a,d))<1e-8 and 0<(x-a)@d<d@d]))
            for t,s in zip(ts,ts[1:]):
                y=a+.5*(t+s)*d; add(extra,y); hubs(y)
        for h in S: leaves(h,extra,True)
    for x in V:
        for a,d in sides:
            if d[0] and 0<(t:=(x[0]-a[0])/d[0])<1: add(extra,a+t*d)
    X=S[:]
    for x in extra: add(X,x)
    return np.array(S),np.array(X)

class LP:
    def __init__(self,x,R):
        n=self.n=len(x); i,j=np.triu_indices(n,1); z=np.arange(n); e=n+np.arange(len(i))
        self.q=x*x
        rows=[2*z,2*z+1,z*0+2*n];cols=[z,z,z];vals=[-x[:,0],-float(R)*x[:,1],np.ones(n)]
        for k in (0,1):
            t=x[i,k]-x[j,k]
            rows.extend([2*i+k,2*j+k]);cols.extend([e,e]);vals.extend([t,-t])
        self.M=coo_matrix((np.concatenate(vals),(np.concatenate(rows),np.concatenate(cols))),
                          shape=(2*n+1,n+len(i))).tocsc()
        self.c=np.zeros(n+len(i)); self.b=np.r_[np.zeros(2*n),1.]
    def opt(self,w):
        self.c[:self.n]=-self.q@w
        z=linprog(self.c,A_eq=self.M,b_eq=self.b,method="highs-ds",
                  options={"primal_feasibility_tolerance":1e-9,"dual_feasibility_tolerance":1e-9})
        if not z.success: raise ArithmeticError(z.message)
        return z.x[:self.n]@self.q,z

def frontier(M):
    u=np.array([1.,0.]); v=1-u
    p=M.opt(v)[0]; q=M.opt(u)[0]
    ns=[(v,p),(u,q)]; todo=[(p,q)]
    while todo:
        p,q=todo.pop()
        w=np.array([p[1]-q[1],q[0]-p[0]])
        if np.min(w)<=1e-10: continue
        w/=sum(w); s=M.opt(w)[0]
        if w@(s-(p+q)/2)>1e-9:
            todo.extend(((p,s),(s,q)))
            if len(todo)>40: raise ArithmeticError("recursion")
        else: ns.append((w,s))
    return ns

def polygon(rng,it):
    n=3+it%2
    while True:
        if it%6<3:
            k=int(rng.choice([-3,-2,-1,1,2,3]))
            a,b=sorted(map(int,rng.choice(np.arange(-10,11),2,replace=False)))
            c,d=sorted(map(int,rng.choice(np.arange(-10,11),2,replace=False)))
            h,l=map(int,rng.integers(1,7,2))
            pts=[(a,k*a+h),(b,k*b+h),(c,k*c-l)]
            if n==4: pts.append((d,k*d-l+int(rng.integers(-2,3))))
        else: pts=[tuple(map(int,p)) for p in rng.integers(-7,8,(n,2))]
        try: hull=ConvexHull(pts)
        except QhullError: continue
        if len(hull.vertices)!=n: continue
        V=[pts[i] for i in hull.vertices]
        if all(det(a,b)>0 for a,b in zip(V,V[1:]+V[:1])): return V

rates=list(map(F,["11/10","4/3","7/4","9/4","13/5","10/3","9/2","13/2","19/2","15","32","64"]))
rng=np.random.default_rng(8003991)
t=time.monotonic(); trials=failed=checks=0; bymode=[0]*4; worst=None; hits=[]
while time.monotonic()-t<225 and len(hits)<4:
    V=polygon(rng,trials); mode=(trials//2)%4; trials+=1
    r=rates[int(rng.integers(len(rates)))]
    S,X=sites(V,r,mode)
    scale=np.max(np.abs(V),axis=0)
    try:
        ns=frontier(LP(S/scale,r))
        if len(ns)<=3 and all(min(p)<1e-8 for w,p in ns[:2]) and trials%17: continue
        T=LP(X/scale,r)
        for w,p in ns:
            q,z=T.opt(w); gap=float(w@(q-p)); checks+=1
            rec=(gap,V,str(r),mode,w.tolist(),p.tolist(),q.tolist(),len(S),len(X))
            if worst is None or gap>worst[0]: worst=rec
            if gap>1e-7:
                I=np.flatnonzero(z.x[:T.n]>1e-8)
                hits.append((rec,[(int(i),X[i].tolist(),z.x[i]) for i in I]));break
        bymode[mode]+=1
    except ArithmeticError: failed+=1
print("sampled, enriched by mode, normals, failures:",trials,bymode,checks,failed)
print("hits:",hits if hits else "none")
print("largest difference:",worst)
```
