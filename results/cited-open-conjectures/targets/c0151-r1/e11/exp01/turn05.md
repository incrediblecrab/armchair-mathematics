```python
from pathlib import Path
w=Path("k5trace8_cache")
assert (w/"data.npz").exists(), "eight-slot cache did not persist"
(w/"factorfit.py").write_text(r'''
import os
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","NUMEXPR_NUM_THREADS"):
    os.environ[k]="1"
import time,sys
from pathlib import Path
import numpy as np
from scipy import sparse
from scipy.optimize import minimize
W=Path(__file__).parent
data=np.load(W/"data.npz")
H,C,den,eq,R=(data[k] for k in ("H","C","den","eq","R"))
n=len(H); off=np.cumsum([0,*R**2])
F=sparse.load_npz(W/"F.npz").astype(float)/1120
F.sort_indices()
vs=[data["v"+str(j)] for j in range(3)]
M=np.zeros((n,9));M[:,2:]=C/den*4.**np.arange(2,9)
A=np.stack([M[:,j+5]-M[:,j+4]-5*M[:,j+3]-3*M[:,j+2] for j in range(4)],1)
b=9-(M[:,4]+2*M[:,3]+M[:,2])/16
base=np.array([-.312724333,.0752107009,.0498688266,-.0149228177])
bb=b-A@base
# Whiten the four h directions in units of order-eight residuals.
_,ss,Vt=np.linalg.svd(A,full_matrices=False)
T=(Vt.T/ss)*np.sqrt(n)*.32
AT=A@T
x=np.r_[np.arange(-32,0)/16,np.arange(97)/32]
E=x[:,None]**np.arange(4)
d=np.where(x<0,1/(16*(3-np.minimum(x,0))),-(x+5)/(16*(1+np.maximum(x,0))**2))
ET=E@T
gs=.8/np.maximum(np.linalg.norm(ET,axis=1),1e-10)
ET=gs[:,None]*ET; dd=(d-E@base)*gs
# Independent row scalings for flag factors, with exact balanced kernel
# imposed by orthogonal projection in the scaled coordinates.
sc=[];P=[]
for j,r in enumerate(R):
    fr=np.asarray(F[:,off[j]:off[j+1]].mean(axis=0)).reshape(r,r)
    marg=(fr.sum(0)+fr.sum(1))/2
    s=np.clip((.6/np.maximum(marg,1e-7))**.35,1,18)
    u=vs[j]*s
    sc.append(s);P.append(np.eye(r)-np.outer(u,u)/(u@u))

def pack(c,Y):
    return np.concatenate([np.linalg.solve(T,c-base)]+[(y/s[:,None]).ravel() for y,s in zip(Y,sc)])
def split(z,ranks):
    pos=4; ys=[]
    for r,k,s,p in zip(R,ranks,sc,P):
        ys.append(s[:,None]*(p@z[pos:pos+r*k].reshape(r,k)));pos+=r*k
    return base+T@z[:4],ys
def gramvec(ys):
    return np.concatenate([(y@y.T).ravel() for y in ys])
def residual(z,ks):
    _,Y=split(z,ks)
    return AT@z[:4]+F@gramvec(Y)-bb, ET@z[:4]-dd
def save(z,ks):
    c,Y=split(z,ks)
    np.savez(W/"fit.npz",c=c,**{"Y"+str(j):y for j,y in enumerate(Y)})
def summary(z,ks):
    r,g=residual(z,ks)
    print("full max,eq,grid; >0,>.05; c",round(r[~eq].max(),7),
          round(abs(r[eq]).max(),7),round(g.max(),7),
          (r[~eq]>0).sum(),(r>.05).sum(),split(z,ks)[0],flush=True)

def run(seconds=244):
    rng=np.random.default_rng(815)
    ck=W/"fit.npz"
    if ck.exists():
        a=np.load(ck);Y=[a["Y"+str(j)] for j in range(3)];c=a["c"]
    else:
        ks=[5,6,6]
        Y=[s[:,None]*(p@rng.normal(0,.27,(r,k))) for s,p,r,k in zip(sc,P,R,ks)]
        c=base
    ks=[y.shape[1] for y in Y];z=pack(c,Y)
    start=time.monotonic()
    summary(z,ks)
    ids=np.array([],dtype=int)
    mult=np.zeros(n);mg=np.zeros(len(dd))
    for stage in range(30):
        r,g=residual(z,ks)
        q=np.flatnonzero(~eq);hard=q[np.argsort(r[q])[-550:]]
        ids=np.unique(np.r_[np.flatnonzero(eq),hard,
               rng.choice(q,250,replace=False),ids[(r[ids]>-.15)|(mult[ids]>0)]])
        f=F[ids];ft=f.T.tocsr()
        ac=AT[ids];bc=bb[ids];e=eq[ids]
        # Shift the nonforced rows strictly inside the desired cone.
        goal=.045
        reg=1e-7 if stage<3 else 3e-9
        # Keep the active constraint norm conditioned independently of count.
        weight=np.where(e,6.,1.)
        def fun(z):
            _,Y=split(z,ks)
            t=(ac@z[:4]+f@gramvec(Y)-bc+np.where(e,0.,goal))*weight+mult[ids]
            t=np.where(e,t,t.clip(0))
            g=(ET@z[:4]-dd+.001)+mg
            g=g.clip(0)
            gz=ac.T@(t*weight)+ET.T@g
            flat=ft@(t*weight)
            gy=[]
            for j,y in enumerate(Y):
                a=flat[off[j]:off[j+1]].reshape(R[j],R[j])
                gy.append((P[j]@(sc[j][:,None]*((a+a.T)@y))).ravel())
            grad=np.concatenate([gz,*gy])+reg*z
            return .5*(t@t+g@g+reg*(z@z)),grad
        cnt=[0]
        def cb(z):
            cnt[0]+=1
            if time.monotonic()-start>seconds:raise StopIteration
        opt=minimize(fun,z,jac=True,method="L-BFGS-B",callback=cb,
             options={"maxiter":260 if stage<3 else 420,"maxcor":22,
                      "ftol":2e-15,"gtol":3e-8,"maxls":32})
        z=opt.x
        r,g=residual(z,ks)
        print("stage",stage,"active",len(ids),"iters",cnt[0],
              "loss",opt.fun,"time",round(time.monotonic()-start,1),flush=True)
        summary(z,ks);save(z,ks)
        if max(r[~eq].max()+.02,abs(r[eq]).max()-1e-8,g.max()+1e-4)<0:break
        if time.monotonic()-start>seconds:break
        if stage>=3:
            u=mult[ids]+weight*(r[ids]+np.where(e,0.,goal))
            mult[ids]=.72*np.where(e,u,u.clip(0))
            mg=.72*(mg+g+.001).clip(0)
if __name__=="__main__":run()
''')
import subprocess,sys
subprocess.run([sys.executable,str(w/"factorfit.py")],check=True)
```
