```python
import numpy as np
from math import sqrt, pi
from numpy.polynomial.legendre import leggauss
from scipy.optimize import linprog

V = np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]],float)
R0 = sqrt(2/3)
g,w = leggauss(40)
def mass(t,R):
    lo,hi = max(-1,t-R),min(1,t+R)
    if lo>=hi: return 0.
    # Split the outer integral where a sphere hits a slice side or corner.
    # In a slice, relative to the center, the sides are p=a+bx and q=c+dx.
    ps = [(-sqrt(2)*t+s/sqrt(2),s/sqrt(2)) for s in [-1,1]]
    qs = [(1/sqrt(2),-1/sqrt(2))]
    cuts = [lo,hi]
    for (a,b),(c,d) in [(p,(0,0)) for p in ps]+[((0,0),q) for q in qs]+[(p,q) for p in ps for q in qs]:
        roots = np.roots([1+b*b+d*d,2*(a*b+c*d-t),t*t+a*a+c*c-R*R])
        cuts.extend(z.real for z in roots if abs(z.imag)<1e-12 and lo<z.real<hi)
    e = np.unique(cuts)
    h = np.diff(e)[:,None]/2
    x = ((e[1:]+e[:-1])[:,None]/2+h*g).ravel()
    wx = (h*w).ravel()
    D = np.maximum(0,R*R-(x-t)**2)
    b,q = (1+x)/sqrt(2),(1-x)/sqrt(2)
    l = np.maximum(-np.sqrt(D),-b-sqrt(2)*t)
    u = np.maximum(l,np.minimum(np.sqrt(D),b-sqrt(2)*t))
    k = np.sqrt(np.maximum(0,D-q*q))
    e = np.stack([l,np.clip(-k,l,u),np.clip(k,l,u),u])
    h = np.diff(e,axis=0)/2
    p = (e[1:]+e[:-1])[:,:,None]/2+h[:,:,None]*g
    chord = (2/pi)*np.arcsin(np.minimum(1,q[:,None]/np.sqrt(np.maximum(1e-40,D[:,None]-p*p))))
    return np.sum(h*wx*(chord@w))

def lines(n):
    f=np.array([[i,j,n-i-j] for i in range(n+1) for j in range(n+1-i)],float)/n
    i,j=np.triu_indices(len(f))
    # Swap the first two vertices to exchange the incident faces. Swapping
    # their two common vertices reverses the last two barycentric weights.
    keep=f[i,1]+f[j,1]>=f[i,2]+f[j,2]-1e-12
    i,j=i[keep],j[keep]
    a,b=f[i]@V[[1,2,3]],f[j]@V[[0,2,3]]
    L=np.linalg.norm(b-a,axis=1)
    ok=L>1e-9
    return a[ok],((b-a)[ok]/L[ok,None]),L[ok]

def columns(lines,atoms):
    a,u,L=lines
    H=np.empty((len(L),len(atoms)),dtype=np.float64,order='F')
    for t in np.unique(atoms[:,0]):
        ids=np.where(atoms[:,0]==t)[0]
        v=V if t!=0 else V[:1]
        z=a[:,None,:]-t*v
        s=np.einsum('ijk,ik->ij',z,u)
        d=np.maximum(0,np.einsum('ijk,ijk->ij',z,z)-s*s)
        for j in ids:
            R=atoms[j,1]
            h2=R*R-d
            h=np.sqrt(np.maximum(h2,1e-30))
            H[:,j]=np.mean(np.where(h2>1e-12,(np.arcsin(np.clip((s+L[:,None])/h,-1,1))-np.arcsin(np.clip(s/h,-1,1)))/pi,0),axis=1)
    return H

atoms=[]
for t in [-.6,-1/3,-.17,0,.05,.1,.2,.3,.35,.4,.5,.6,.7,.8,.9,1,1.15]:
    for R in np.unique(np.round(np.r_[np.arange(.2,2.51,.1),R0,1/sqrt(3),sqrt(1.5)*abs(t),sqrt(2)*abs(t)],10)):
        if R>.01: atoms.append((t,R))
atoms=np.array(atoms)
M=np.array([mass(*a) for a in atoms])
H=columns(lines(16),atoms)
print("matrix",H.shape,"center baseline",mass(0,R0))
ids=np.where((M>1e-5)&(np.max(H,axis=0)>0))[0]
H,M,atoms=H[:,ids],M[ids],atoms[ids]
def solve(H,M):
    active=np.unique(np.r_[np.argmax(H,axis=0),np.arange(0,len(H),max(1,len(H)//64))])
    for step in range(120):
        res=linprog(-M,A_ub=H[active],b_ub=np.ones(len(active)),bounds=(0,None),method='highs')
        assert res.success,res.message
        loads=H@res.x
        if max(loads)<1+5e-8: break
        bad=np.flatnonzero(loads>1+5e-8)
        active=np.union1d(active,bad[np.argsort(loads[bad])[-24:]])
    return res.x
x=solve(H,M)
ids=np.flatnonzero(x>1e-7)
print("sample LP optimum",x@M,"nonzero atoms: t R mass weight")
for j in ids: print(*np.round([*atoms[j],M[j],x[j]],8))
# Refine constraints for the selected atoms, allowing weights to reoptimize.
selected=atoms[ids]
Hs=H[:,ids]
for n in [25,38]:
    h=columns(lines(n),selected)
    print("grid",n,"sup of preceding solution",np.max(h@x[ids]))
    Hs=np.vstack((Hs,h))
    xx=solve(Hs,M[ids])
    print("refined objective",xx@M[ids],"weights",np.round(xx,7))
    x[ids]=xx
```
