```python
import numpy as np
from math import sqrt, pi
from numpy.polynomial.legendre import leggauss
from scipy.optimize import linprog

# Test a continuous candidate dual: segment from the midpoint of one edge
# to a uniformly chosen point of the opposite edge. Every segment is
# saturated by the centered R0 atom (distance <= r, endpoint norms >= 1).
V=np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]],float)
r=1/sqrt(3); R0=sqrt(2/3)
g,w=leggauss(28)
def cap(d,R):
    if d>=R: return 0.
    if d<=-R: return pi*R**2
    return R**2*np.arccos(d/R)-d*sqrt(max(0,R*R-d*d))
def mass(t,R):
    if 0<=t<=1 and R<=1-t:
        return pi*R**2-cap((1+3*t)*r,R)-3*cap((1-t)*r,R)
    lo,hi=max(-1,t-R),min(1,t+R)
    if lo>=hi:return 0.
    ps=[(-sqrt(2)*t+s/sqrt(2),s/sqrt(2)) for s in [-1,1]]
    qs=[(1/sqrt(2),-1/sqrt(2))]
    cuts=[lo,hi]
    for (a,b),(c,d) in [(p,(0,0)) for p in ps]+[((0,0),q) for q in qs]+[(p,q) for p in ps for q in qs]:
        A=1+b*b+d*d; B=a*b+c*d-t; C=t*t+a*a+c*c-R*R
        if B*B>A*C:
            for z in [(-B-sqrt(B*B-A*C))/A,(-B+sqrt(B*B-A*C))/A]:
                if lo<z<hi:cuts.append(z)
    e=np.unique(cuts);h=np.diff(e)[:,None]/2
    x=((e[1:]+e[:-1])[:,None]/2+h*g).ravel()
    wx=(h*w).ravel()
    D=np.maximum(0,R*R-(x-t)**2)
    b,q=(1+x)/sqrt(2),(1-x)/sqrt(2)
    l=np.maximum(-np.sqrt(D),-b-sqrt(2)*t)
    u=np.maximum(l,np.minimum(np.sqrt(D),b-sqrt(2)*t))
    k=np.sqrt(np.maximum(0,D-q*q))
    e=np.stack([l,np.clip(-k,l,u),np.clip(k,l,u),u])
    h=np.diff(e,axis=0)/2
    p=(e[1:]+e[:-1])[:,:,None]/2+h[:,:,None]*g
    chord=2/pi*np.arcsin(np.minimum(1,q[:,None]/np.sqrt(np.maximum(1e-40,D[:,None]-p*p))))
    return np.sum(h*wx*(chord@w))

# Positive and negative a give equal loads for each symmetrized atom.
N=160
a=(np.arange(N)+.5)/N
B=np.array([-1.,0.,0.]); A=np.stack([a*0+1,a,a],axis=1)
L=np.linalg.norm(A-B,axis=1)
u=(A-B)/L[:,None]
def loads(t,Rs):
    z=B-t*V
    s=u@z.T
    d=np.maximum(0,np.sum(z*z,axis=1)-s*s)
    h2=Rs[:,None,None]**2-d
    h=np.sqrt(np.maximum(1e-30,h2))
    return np.mean(np.where(h2>1e-14,(np.arcsin(np.clip((s+L[:,None])/h,-1,1))-np.arcsin(np.clip(s/h,-1,1)))/pi,0.),axis=2)

rows=[]; H=[]
for t in np.unique(np.r_[np.linspace(-.65,1.35,81),-1/3,-1,1.5,2]):
    Rs=np.unique(np.r_[np.arange(.025,2.51,.025),r,R0,3.,4.,8.,abs(t)*sqrt(1.5),abs(t)*sqrt(2)])
    Rs=Rs[Rs>0]
    M=np.array([mass(t,R) for R in Rs])
    ok=M>1e-8
    rows.extend(zip(np.repeat(t,ok.sum()),Rs[ok],M[ok]))
    H.append(loads(t,Rs[ok]))
rows=np.array(rows);H=np.vstack(H)
D=rows[:,2]*.75-H.mean(axis=1)
print("uniform-chord maximum deficit by center range (t,R,M,deficit)")
for l,u0 in [(-2,-.01),(-.01,.01),(.01,.3),(.3,.6),(.6,1),(1,3)]:
    ids=np.flatnonzero((rows[:,0]>=l)&(rows[:,0]<u0))
    j=ids[np.argmax(D[ids])]
    print(np.round(np.r_[rows[j],D[j]],8))
# Try density in a proportional to 1+k*(2a-1); find admissible k interval.
C=(H@(2*a-1))/N
print("lower and upper bounds on linear tilt",np.max(D[C>1e-8]/C[C>1e-8]),np.min(D[C< -1e-8]/C[C< -1e-8]))
# Try a piecewise constant distribution on eight equal intervals.
J=H.reshape(len(H),8,-1).mean(axis=2)
res=linprog(np.r_[np.zeros(8),1],A_ub=np.c_[-J,-np.ones(len(J))],b_ub=-.75*rows[:,2],A_eq=[np.r_[np.ones(8),0]],b_eq=[1],bounds=[(0,None)]*8+[(None,None)],method='highs')
print("eight-bin dual weights and worst additive deficit:",np.round(res.x,8))
dd=.75*rows[:,2]-J@res.x[:8]
for j in np.argsort(dd)[-6:][::-1]: print("tight:",np.round(np.r_[rows[j],dd[j]],8))
```
