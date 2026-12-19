```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd
from time import monotonic
import numpy as np
from scipy.optimize import minimize
import sympy as sp

n = 17
C, I = [], []
edges = [(i,(i+d)%n) for d in (1,2,3) for i in range(n)]
V = np.zeros((51,n))
for k,(i,j) in enumerate(edges):
    V[k,[i,j]] = 1
for step,lens in ((4,(4,4,3,3,3)),(7,(4,3,4,3,3))):
    for s in range(n):
        block = np.roll(np.repeat(range(5),lens),s)
        C.append([k for k,(i,j) in enumerate(edges[:34]) if block[i]!=block[j]])
        I.append([34+s,34+(s+step)%n])
C,I = np.array(C),np.array(I)
ec = [[edges[k] for k in row] for row in C]
ei = [[edges[k] for k in row] for row in I]

def exact(w):
    cv = [sum(w[i]*w[j] for i,j in t) for t in ec]
    iv = [sum(w[i]*w[j] for i,j in t) for t in ei]
    sc = max(3*c-13*i for c,i in zip(cv,iv))
    if any(c and not i for c,i in zip(cv,iv)) or not any(iv):
        return None,sc
    return max(Fraction(c,i) for c,i in zip(cv,iv) if i),sc

def spectral(w):
    sup=[i for i in range(n) if w[i]]
    adj=lambda i,j: 3<=abs(i-j)<=14
    omega=max(k for k in range(1,6) if any(
        all(adj(i,j) for i,j in combinations(t,2)) for t in combinations(sup,k)))
    M=sp.Matrix([[w[j]*int(adj(i,j)) for j in sup] for i in sup])
    p=M.charpoly().as_poly()
    bound=sp.Rational(sum(w)*(omega-1),omega)**2
    for prec in (5,20,50):
        roots=p.intervals(eps=sp.Rational(1,10**prec))
        lo=sum(m*max(0,a)**2 for (a,b),m in roots)
        hi=sum(m*max(0,b)**2 for (a,b),m in roots)
        if hi<bound or lo>bound:
            print("cell sizes",w,"occupied clique",omega,"squared bound",bound,
                  "positive root intervals and multiplicities",
                  [(ab,m) for ab,m in roots if ab[1]>0],
                  "s+ enclosure",(lo,hi),"spectral excess",lo>bound,flush=True)
            return
    print("spectral comparison unresolved",p.as_expr(),flush=True)

# Minimize the actual maximum C/I, not an outer relaxation. A separate
# epigraph variable allows several active partitions at a nonsmooth minimum.
def search(h,R):
    last=None
    def eval_(x):
        nonlocal last
        if last is None or not np.array_equal(last[0],x):
            p=np.exp(V[:,:-1]@x[:-1])
            c=p[C]; i=p[I]
            sc=c.sum(axis=1); si=i.sum(axis=1)
            r=np.log(sc/si)
            g=(np.einsum("pq,pqk->pk",c,V[C,:-1])/sc[:,None]
               -np.einsum("pq,pqk->pk",i,V[I,:-1])/si[:,None])
            last=x.copy(),x[-1]-r,np.column_stack((-g,np.ones(34)))
        return last
    x=np.r_[np.clip(h[:-1]-h[-1],-R,R),0.]
    x[-1]=-eval_(x)[1].min()+0.001
    g=np.r_[np.zeros(16),1.]
    sol=minimize(lambda x:x[-1],x,jac=lambda x:g,method="SLSQP",
                 bounds=[(-R,R)]*16+[(-20,25)],
                 constraints={"type":"ineq","fun":lambda x:eval_(x)[1],
                              "jac":lambda x:eval_(x)[2]},
                 options={"maxiter":180,"ftol":2e-10})
    return np.r_[sol.x[:-1],0.],float(np.exp(sol.x[-1]-eval_(sol.x)[1].min()))

rng=np.random.default_rng(1711)
best=None
bestsmall=None
record=None
hist=Counter()
near=[]
start=monotonic()
for it in range(1200):
    if monotonic()-start>235:
        break
    R=(6,12,24,36)[(it//8)%4]
    kind=it%8
    if kind==0 and record is not None:
        h=record+rng.normal(0,0.8,n)
    elif kind==1:
        h=rng.normal(0,1.2,n)
    elif kind==2:
        h=np.zeros(n)
        holes=np.roll(np.array([0,3,5,8,11,14]),int(rng.integers(6)))
        h[holes]=-rng.uniform(2,7,len(holes))
        h+=rng.normal(0,.35,n)
    elif kind==3:
        h=-(rng.random(n)<rng.uniform(.2,.6))*rng.uniform(2,R/2,n)
    elif kind==4 and near:
        h=near[rng.integers(len(near))]+rng.normal(0,2,n)
    elif kind==5:
        h=-np.ones(n)*rng.uniform(2,R/2)
        inds=(np.arange(5)*3+int(rng.integers(n)))%n
        h[inds]=rng.uniform(-1,1,5)
    else:
        h=rng.uniform(-R/2,R/2,n)
    h,r=search(h,R)
    hist[int(10*r) if r<100 else 1000]+=1
    if r<6.2 and len(near)<100:
        near.append(h.copy())
    x=np.exp(h-h.max())
    failure=False
    for scale in (4,12,32,1000,10**7,10**14):
        for floor in (0,1):
            w=[max(floor,int(round(float(y)*scale))) for y in x]
            d=gcd(*w); w=[j//d for j in w]
            rat,score=exact(w)
            if score<0:
                print("EXACT STRICT PARTITION FAILURE",w,"max score",score,
                      "max C/I",rat,flush=True)
                spectral(w)
                failure=True
                break
            if rat is not None and (best is None or rat<best):
                best,record=rat,h.copy()
                if it<6 or rat<Fraction(9,2):
                    print("best exact ratio",rat,"cell sizes",w,
                          "max score",score,flush=True)
            if rat is not None and max(w)<=32 and (bestsmall is None or rat<bestsmall[0]):
                bestsmall=(rat,w,score)
        if failure:
            break
    if failure:
        break
    if it in (19,99,299,599):
        print("starts",it+1,"best exact ratio",best,"small cell record",bestsmall,
              "elapsed",round(monotonic()-start,1),flush=True)
print("completed starts",sum(hist.values()),"best exact ratio",best,
      "small cell record",bestsmall,"floating ratio histogram (floor 10r)",
      sorted(hist.items())[:25],flush=True)
```
