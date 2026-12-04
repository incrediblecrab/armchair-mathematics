```python
import os
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"): os.environ[k]="1"
import itertools, math, time, random
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from scipy.spatial import ConvexHull, QhullError
from fractions import Fraction as F

def det(x,y): return x[0]*y[1]-x[1]*y[0]
def roots(A,B,C):
    if not A: return [-C/B] if B else []
    if not C: return [0,-B/A]
    if abs(A+B+C)<1e-12: return [1,C/A]
    D=B*B-4*A*C
    if D<0: return []
    if not D: return [-B/(2*A)]
    q=-.5*(B+math.copysign(math.sqrt(D),B))
    return [q/A,C/q]

def dictionary(V,r):
    r=float(r); rate=np.array([1.,r]); S=[]
    sides=list(zip(V,np.roll(V,-1,axis=0)-V))
    def add(x):
        if all(np.max(abs(x-y))>1e-9 for y in S): S.append(x)
    for a,d in sides:
        add(a)
        for c,h in ((a[0],d[0]),(a[1],d[1]),(det(d,rate*a),det(d,rate*d))):
            if h and 0<(t:=-c/h)<1: add(a+t*d)
        for h in V:
            for t in roots(det(d,rate*d),det(d,rate*a)+det(a-h,rate*d),det(a-h,rate*a)):
                if 1e-10<t<1-1e-10: add(a+t*d)
    return np.array(S)

class LP:
    def __init__(self,x,r):
        n=self.n=len(x); i,j=np.triu_indices(n,1); z=np.arange(n); e=n+np.arange(len(i))
        self.q=x*x
        rows=[2*z,2*z+1,z*0+2*n];cols=[z,z,z];vals=[-x[:,0],-float(r)*x[:,1],np.ones(n)]
        for k in (0,1):
            t=x[i,k]-x[j,k]
            rows.extend([2*i+k,2*j+k]); cols.extend([e,e]); vals.extend([t,-t])
        self.M=coo_matrix((np.concatenate(vals),(np.concatenate(rows),np.concatenate(cols))),
                          shape=(2*n+1,n+len(i))).tocsc()
        self.c=np.zeros(n+len(i)); self.b=np.r_[np.zeros(2*n),1.]
        self.E=np.vstack((np.ones(n),x.T,x[:,0]*x[:,1]))
        self.cache={}
    def opt(self,w):
        k=tuple(w)
        if k not in self.cache:
            self.c[:self.n]=-self.q@w
            z=linprog(self.c,A_eq=self.M,b_eq=self.b,method="highs-ds",options={
                "primal_feasibility_tolerance":1e-9,"dual_feasibility_tolerance":1e-9})
            if not z.success: raise ArithmeticError(z.message)
            self.cache[k]=(z.x[:self.n]@self.q,z.x[:self.n])
        return self.cache[k]
    def static(self,w):
        z=linprog(-self.q@w,A_eq=self.E,b_eq=[1,0,0,0],method="highs")
        if not z.success: raise ArithmeticError(z.message)
        return -z.fun

def normals(M):
    p=M.opt([0,1])[0]; q=M.opt([1,0])[0]
    W=[(np.array([0.,1.]),p),(np.array([1.,0.]),q)]
    todo=[(p,q)]
    while todo:
        p,q=todo.pop()
        w=np.array([p[1]-q[1],q[0]-p[0]])
        if min(w)<2e-10: continue
        w/=sum(w); s=M.opt(w)[0]
        if w@(s-.5*(p+q))>4e-9:
            todo.extend(((p,s),(s,q)))
            if len(todo)>40: raise ArithmeticError("recursion")
        else: W.append((w,s))
    return W

def enrich(V,S,r,mode,active):
    # Work in diagonally scaled coordinates. Pick side starts in the invariant
    # core but outside the hull of dictionary sites that survive cone pruning.
    rate=np.array([1.,float(r)])
    sides=list(zip(V,np.roll(V,-1,axis=0)-V))
    K=S.copy()
    for _ in range(len(S)):
        H=ConvexHull(K); bad=[]
        for i in H.vertices:
            if any(abs(a@K[i]+b)<1e-9 and a@(K[i]*rate)<-1e-8
                   for a,b in zip(H.equations[:,:2],H.equations[:,2])):
                bad.append(i)
        if not bad: break
        K=np.delete(K,bad,axis=0)
    H=ConvexHull(K); Am=H.equations[:,:2]; b=H.equations[:,2]
    P=ConvexHull(V).equations
    def inside(x): return np.max(P[:,:2]@x+P[:,2])<=1e-10
    def viable(x):
        for a,b,c in P:
            # Check every interior stationary point on the exponential orbit.
            if b*x[1] and (v:=-a*x[0]/(float(r)*b*x[1]))>0 and v<1:
                z=v**(1/(float(r)-1))
                if a*x[0]*z+b*x[1]*z**float(r)+c>1e-10: return False
        return True
    X=list(S)
    def add(x):
        if inside(x) and all(max(abs(x[0]-y[0]),abs(x[1]-y[1]))>2e-8 for y in X):
            X.append(x)
    starts=[]; outward=0
    for a,d in sides:
        k=np.argmax(abs(d))
        ts=[0.,1.]+[(x[k]-a[k])/d[k] for x in S if abs(det(x-a,d))<1e-9]
        ts=sorted(set(round(t,12) for t in ts if -1e-8<=t<=1+1e-8))
        ts=sorted(set([i/8 for i in range(1,8)]+[
            (l*(4-i)+h*i)/4 for l,h in zip(ts,ts[1:]) for i in (1,2,3)]))
        for t in ts:
            x=a+t*d
            if not viable(x): continue
            protrusion=max(Am@x+b)
            dist=min(np.linalg.norm(x-y) for y in S)
            if protrusion>1e-7: outward+=1
            if dist>1e-7:
                starts.append((protrusion+.06*dist,tuple(x)))
        for i in range(1,6): add(a+d*i/6)
        add((2*a+d)/3)
    starts.sort(reverse=True)
    chosen=[]
    for score,pt in starts:
        x=np.array(pt)
        if all(np.linalg.norm(x-y)>.025 for y in chosen):
            chosen.append(x)
            if len(chosen)>=7: break
    for x in chosen:
        add(x)
        if mode==0:
            # Exact birth-death prefix geometry, up to float evaluation:
            # x_{j+1}=x_j+beta*(x_j-x_{j-1})-s*Lambda*x_j.
            for beta,s in ((.22,.55/float(r)),(.45,.24/float(r))):
                y=x.copy(); old=y.copy()
                for j in range(7):
                    nxt=y+beta*(y-old)-s*rate*y
                    if not inside(nxt): break
                    add(nxt); old,y=y,nxt
        elif mode==1:
            for s in (.13,.3,.53,.76):
                y=x-s/float(r)*rate*x
                if inside(y):
                    add(y)
                    # Continue each ray to a side and add the endpoint too.
                    for a,d in sides:
                        c=det(-rate*y,d)
                        if abs(c)<1e-11: continue
                        t=det(a-y,-rate*y)/c; h=det(a-y,d)/c
                        if h>0 and 0<t<1: add(a+t*d)
        else:
            for z in (.97,.91,.8,.67):
                y=x*np.array([z,z**float(r)])
                add(y)
                for h in active[:3]: add(.75*y+.25*h)
    return np.array(X),outward

rng=random.Random(277173)
def polygon(k):
    n=3+k%2
    while True:
        if k%4<2:
            V=[(rng.randrange(-7,8),rng.randrange(-6,7)) for j in range(n)]
        else:
            V=[(rng.randrange(-15,16),rng.randrange(-3,4)) for j in range(n)]
            shear=rng.choice([-3,-2,-1,1,2,3])
            V=[(u,v+shear*u) for u,v in V]
        try: H=ConvexHull(V)
        except QhullError: continue
        if len(H.vertices)==n and np.max(H.equations[:,2])< -1e-8:
            return [V[i] for i in H.vertices]

t=time.monotonic(); trials=done=checks=fail=horns=0; best=None; hard=[]; hits=[]
while time.monotonic()-t<222 and not hits:
    V=polygon(trials); mode=(trials//2)%3; trials+=1
    r=F(rng.choice(["7/4","5/2","3","4","5","7","11","18","32"]))
    V0=np.array(V,dtype=float); scale=np.max(abs(V0),axis=0)
    S=dictionary(V0,r)/scale; M=LP(S,r)
    try:
        W=normals(M)
        dynamic=[]
        for w,p in W:
            loss=M.static(w)-w@p
            if loss>2e-5:
                dynamic.append((loss,w,p))
        if not dynamic: continue
        loss,w0,p0=max(dynamic,key=lambda x:x[0])
        active=[S[i] for i in np.argsort(-M.opt(w0)[1]) if M.opt(w0)[1][i]>1e-8]
        X,count=enrich(V0/scale,S,r,mode,active)
        horns+=int(count>0); T=LP(X,r)
        for w,p in W:
            q,m=T.opt(w); gap=float(w@(q-p)); checks+=1
            rec=(gap,V,str(r),mode,w.tolist(),p.tolist(),q.tolist(),len(S),len(X))
            if best is None or gap>best[0]: best=rec
            if gap>2e-7:
                hits.append((rec,[(list(x*scale),v) for x,v in zip(X,m) if v>1e-8]))
                break
        done+=1
        rec=(len(dynamic),len(W),round(loss,7),V,str(r),count,len(S),len(X),
             [(np.round(w,8).tolist(),np.round(p*scale**2,8).tolist()) for w,p in W])
        if len(hard)<4 or rec[:3]>hard[-1][:3]:
            hard.append(rec); hard.sort(key=lambda t:t[:3],reverse=True); hard=hard[:4]
    except (ArithmeticError,QhullError): fail+=1
print("polygons screened, force-active enriched, with sampled protrusion, normals tested, failures:",
      trials,done,horns,checks,fail)
print("largest gap:",best)
print("most kinetically constrained frontiers (normal in scaled coordinates; moments in raw coordinates):")
for row in hard: print(row)
print("hits:",hits)
```
