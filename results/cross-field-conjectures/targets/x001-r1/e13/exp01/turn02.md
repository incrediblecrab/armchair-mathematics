```python
import os
os.environ["OPENBLAS_NUM_THREADS"] = os.environ["OMP_NUM_THREADS"] = "1"
from itertools import product
from fractions import Fraction as F
import numpy as np

edges = [(0,0,1),(1,0,-1),(1,1,1),(0,1,-1)]
reps = [(0,0,1,0,0,1,0,0,1,1,0,0),
        (0,0,2,0,1,1,0,1,1,0,1,1),
        (0,1,2)*4]
def physical_orbit(x):
    seen = {x}
    todo = [x]
    while todo:
        q = np.array(todo.pop()).reshape(4,3)
        gens = [np.roll(q,1,axis=0),q[::-1],q[:,[0,2,1]]]
        for j in (1,2,3):
            t = q.copy()
            t[0] = np.roll(t[0],1)
            t[j] = np.roll(t[j],-1)
            gens.append(t)
        for t in gens:
            z = tuple(t.ravel().tolist())
            if z not in seen:
                seen.add(z)
                todo.append(z)
    return seen
orbits = [physical_orbit(x) for x in reps]
assert len(set.union(*orbits)) == 297
print("Orbit sizes under cycle dihedral symmetries and outcome relabelings:",
      [len(o) for o in orbits], flush=True)

def matrix(x):
    q = np.array(x).reshape(4,3)
    N = np.zeros((6,6),dtype=int)
    for h,(a,b,o) in enumerate(edges):
        for i,j in product(range(3),repeat=2):
            N[3*a+i,3*b+j] = (-1)**(a*b)*q[h,(o*(j-i))%3]
    return N,6*sum(x[:3])

S = np.array([(1,)+s for s in product((-1,1),repeat=5)])
rng = np.random.default_rng(261124604)
def normalize(x,old):
    n = np.linalg.norm(x,axis=-1,keepdims=True)
    return np.where(n>1e-15,x/np.maximum(n,1e-100),old)
def spread(x):
    # Largest within-triple squared sine; insensitive to antipodal vectors.
    return np.maximum.reduce([1-(x[:,a+i]*x[:,a+j]).sum(-1)**2
            for a in (0,3) for i,j in ((0,1),(1,2),(2,0))])
def chart(X,Q):
    sg = np.where(X[:,0]>=0,1,-1)
    k = np.rint(Q*(sg[:,None]*X[:,1:])/(1+abs(X[:,:1]))).astype(int)
    return [(int(s),*map(int,row)) for s,row in zip(sg,k)]
def unchart(rows,Q):
    out=[]
    for s,*k in rows:
        h=sum(z*z for z in k)
        out.append([F(s*z,Q*Q+h) for z in [Q*Q-h,*[2*Q*t for t in k]]])
    return np.array(out,dtype=object)
def exact_score(N,D,U,V,Q):
    u,v = chart(U,Q),chart(V,Q)
    A,B = unchart(u,Q),unchart(v,Q)
    H = (A.T @ N @ B)*F(1,int(D))
    return sum(z*z for z in H.ravel()),u,v

seed=(5,1,1,5,1,1,1,5,1,5,1,1)
for name,x in zip(("seed","v1","v2","v3"),(seed,*reps)):
    N,D=matrix(x)
    c=np.abs(S@N).sum(1)
    assert c.max()==D
    print(name,"classical score numerator / multiplicity (denominator",D,"):",
          np.unique(c,return_counts=True),flush=True)
    M=N/D
    tight=S[c==D]
    for r in (2,3):
        B=96
        sigmas=([(1,.14),(1,.48),(1,.86),(1,1)] if r==2 else
                [(1,.14,.06),(1,.48,.22),(1,.86,.43),(1,1,.78)])
        best=(-1,None,None,None)
        best_any=0
        best_final_split=0
        for mode,sig in enumerate([None,*sigmas]):
            sig=np.array(sig if sig is not None else
                         ((1,.65) if r==2 else (1,.65,.30)))
            w0=np.diag(sig/np.linalg.norm(sig))
            U=normalize(rng.normal(size=(B,6,r)),0)
            V=normalize(rng.normal(size=(B,6,r)),0)
            # 48 independent full-sphere starts, 24 independently split
            # CHSH frames, 24 independently perturbed tight classical cuts.
            for k in range(B//2,B):
                if k<3*B//4:
                    angle=rng.uniform(0,2*np.pi)
                    p=np.zeros(r); p[:2]=[np.cos(angle),np.sin(angle)]
                    q=np.zeros(r); q[:2]=[-p[1],p[0]]
                    a,b=np.linalg.norm(w0@p),np.linalg.norm(w0@q)
                    baseU=np.repeat([(a*p+b*q)/np.hypot(a,b),
                                     (a*p-b*q)/np.hypot(a,b)],3,axis=0)
                    baseV=np.repeat([w0@p/a,w0@q/b],3,axis=0)
                else:
                    s=tight[rng.integers(len(tight))]
                    t=np.sign(s@N)
                    t=np.where(t==0,rng.choice([-1,1],6),t)
                    baseU=np.zeros((6,r)); baseU[:,0]=s
                    baseV=np.zeros((6,r)); baseV[:,0]=t
                jitter=rng.uniform(.08,.8)
                U[k]=normalize(baseU+jitter*rng.normal(size=(6,r)),baseU)
                V[k]=normalize(baseV+jitter*rng.normal(size=(6,r)),baseV)
            W=np.broadcast_to(w0,(B,r,r)).copy()
            for it in range(121):
                H=(U.swapaxes(1,2)@M)@V
                scores=(H*H).sum(axis=(1,2))
                best_any=max(best_any,float(scores.max()))
                if it in (0,1,2,4,8,16,32,64,120) or scores.max()>1+1e-11:
                    split=np.minimum(spread(U),spread(V))
                    mask=(split>=1/32) | (scores>1+1e-11)
                    if mask.any():
                        j=int(np.argmax(np.where(mask,scores,-1)))
                        if scores[j]>best[0]:
                            best=(float(scores[j]),U[j].copy(),V[j].copy(),
                                  (mode,it,j,float(split[j])))
                        if it==120:
                            best_final_split=max(best_final_split,float(scores[j]))
                if mode==0:
                    W=H/np.maximum(np.sqrt(scores)[:,None,None],1e-100)
                U=normalize(((M@V)@W.swapaxes(1,2)),U)
                V=normalize(((M.T@U)@W),V)
        val,U,V,where=best
        Q=4096
        f,u,v=exact_score(N,D,U,V,Q)
        print(name,"r",r,"max squared; max split squared; terminal split squared:",
              "%.12f %.12f %.12f"%(best_any,val,best_final_split),
              "origin(mode,iteration,start,spread)",where,flush=True)
        print("Split witness Q=4096; exact floor(10^12 * norm^2):",
              (10**12*f.numerator)//f.denominator,"U",u,"V",v,flush=True)
        if val>1+1e-11:
            for Q in (4096,10**6,10**9):
                f,u,v=exact_score(N,D,U,V,Q)
                if f>1:
                    print("STRICT: oriented q numerator",x,"M denominator",D,
                          "chart denominator",Q,"U",u,"V",v,
                          "exact squared norm",f,"classical squared",1,flush=True)
                    raise SystemExit
```
