```python
from fractions import Fraction as Q
from itertools import product, combinations
from functools import reduce
from math import gcd, sqrt
import numpy as np
from scipy.optimize import minimize

T = np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]])
E = list(combinations(range(4),2))
def key(h):
    g=reduce(gcd,h)
    return min(tuple(sorted(s*x//g for x in h)) for s in (-1,1))
cuts={}
for n in product(range(-2,3),repeat=3):
    if not any(n) or next(x for x in n if x)<0 or reduce(gcd,n)!=1: continue
    v=2*(T@np.array(n))
    for k in range(min(v)+1,max(v)):
        cuts.setdefault(key(tuple(map(int,v-k))),[]).append((n,k))
print("planes",sum(map(len,cuts.values())),"orbits",len(cuts))

def piece(h):
    h=np.array(h)
    X=list(T[h<=0])
    for i,j in E:
        if h[i]*h[j]<0:
            X.append((h[j]*T[i]-h[i]*T[j])/(h[j]-h[i]))
    X=np.array(X,float)
    F=np.vstack((T,h@T)).astype(float)
    F/=np.linalg.norm(F,axis=1)[:,None]
    return X,F,np.array(list(combinations(range(len(X)),2))).T

def integrate(a,b):
    # Clip each line's active interval independently. Do not equate close
    # endpoint values: small differences can matter at nearly parallel lines.
    diff=a[:,None]-a
    dif2=b[:,None]-b
    dl=dif2-diff
    nonzero=dl!=0
    cross=np.divide(-diff,dl,out=np.zeros_like(dl),where=nonzero)
    lo=np.maximum(0,np.where(dl<0,cross,0).max(axis=1))
    hi=np.minimum(1,np.where(dl>0,cross,1).min(axis=1))
    dead=((~nonzero)&((diff>0) | ((diff==0)&(np.arange(len(a))[:,None]>np.arange(len(a)))))).any(axis=1)
    return np.where(dead,0,np.maximum(0,hi-lo)*((2-lo-hi)*a+(lo+hi)*b)/2).sum()
def cost(P,n):
    X,F,(i,j)=P
    n=np.asarray(n,dtype=float)
    n=n/np.linalg.norm(n)
    H=X@n
    S=np.unique(H)
    g=np.linalg.norm(np.cross(F,n),axis=1)
    V=(X@F[g>1e-12].T)/g[g>1e-12]
    di=H[j]-H[i]
    vi=V[i]; dv=V[j]-vi
    area=0.
    for a,b in zip(S,S[1:]):
        if b-a<1e-13: continue
        mask=(np.minimum(H[i],H[j])<=a)&(np.maximum(H[i],H[j])>=b)
        def widths(t):
            return np.ptp(vi[mask]+((t-H[i[mask]])/di[mask])[:,None]*dv[mask],axis=0)
        area+=(b-a)*integrate(widths(a),widths(b))
    return area/sqrt(2)

rows=[]
for h in sorted(cuts):
    parts=[piece(np.array(h)*s) for s in (1,-1)]
    vals=[[cost(p,n) for n in np.eye(3)] for p in parts]
    rows.append((sum(map(min,vals)),h,vals))
print("equalities and 169/168:")
for v,h,vals in rows:
    if min(abs(v-1),abs(v-169/168))<1e-10:
        print(h,Q(v).limit_denominator(),np.round(vals,9).tolist())
print("first strictly above",min((v,h) for v,h,_ in rows if v>1+1e-9))

def norm(n):
    n=np.array(n,float)
    return n/np.linalg.norm(n)
def tilts(P):
    X,F,(i,j)=P
    ds=X[i]-X[j]
    cr=np.array([np.cross(x,y) for x,y in combinations(ds,2)])
    cr=cr[np.linalg.norm(cr,axis=1)>1e-12]
    ang=np.arange(360)*np.pi*(3-sqrt(5)); z=(np.arange(360)+.5)/360
    ns=np.vstack((np.eye(3),F,cr,np.c_[np.sqrt(1-z*z)*np.cos(ang),np.sqrt(1-z*z)*np.sin(ang),z]))
    ns=np.unique(np.round([norm(n)*(-1 if n[np.argmax(abs(n))]<0 else 1) for n in ns],14),axis=0)
    vals=np.array([cost(P,n) for n in ns])
    best=vals.min(),ns[vals.argmin()]
    starts=[]
    for idx in np.argsort(vals):
        n=ns[idx]
        if all(abs(np.dot(n,v))<.998 for v in starts): starts.append(n)
        if len(starts)==12:break
    for n in starts:
        e=norm(np.cross(n,np.eye(3)[np.argmin(abs(n))])); f=np.cross(n,e)
        make=lambda x:n+x[0]*e+x[1]*f
        res=minimize(lambda x:cost(P,make(x)),[0.,0.],method='Nelder-Mead',
                     options={'xatol':3e-9,'fatol':5e-14,
                              'initial_simplex':np.array([[0.,0.],[.03,0.],[0.,.03]])})
        if res.fun<best[0]-1e-13: best=(res.fun,norm(make(res.x)))
    return best
for v,h,_ in rows:
    if abs(v-169/168)>1e-10:continue
    opt=[tilts(piece(s*np.array(h))) for s in (1,-1)]
    print("benchmark",h,"tilted",sum(t[0] for t in opt),"parts",[(v,n.tolist()) for v,n in opt])
```
