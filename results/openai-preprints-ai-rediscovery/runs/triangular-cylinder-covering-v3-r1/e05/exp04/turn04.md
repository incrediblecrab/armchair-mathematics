```python
import numpy as np
from itertools import product, combinations
from scipy.optimize import linprog

# Common chord cap: discard the union of Q intersect (Q+t*s_i*e_i)
# for three chosen signs. Every surviving coordinate fiber has length <=t,
# so surviving volume / t lower bounds the cost of ANY coordinate cover.
# For a tetrahedron all seven intersection volumes are exact truncated cubes
# in barycentric coordinates. Optimize t analytically interval by interval.
sg=np.array(list(product([1,-1],repeat=3)))
ps=np.array([s for s in sg if np.prod(s)==1])
sub=[c for k in (1,2,3) for c in combinations(range(3),k)]
alpha=np.array([(-1)**len(I) for I in sub])
def capped(V):
    B=np.linalg.inv(np.c_[V,np.ones(4)])[:3,:]
    rows=np.einsum('si,ij->sij',sg,B)
    A=np.array([np.maximum(rows[:,I,:].max(axis=1),0).sum(axis=1) for I in sub]).T
    best=(0.,0.,0)
    for k,H in enumerate(A):
        ends=np.unique(np.r_[0,1/H])
        def val(t):return (1+alpha@np.maximum(1-t*H,0)**3)/t
        for t in ends[1:]:
            best=max(best,(val(t),t,k))
        for lo,hi in zip(ends,ends[1:]):
            active=(lo+hi)*H<2
            a=alpha[active]; h=H[active]
            # value(t)=c0/t+c1+c2*t+c3*t^2.
            c0=1+sum(a); c2=3*(a@h**2); c3=-a@h**3
            if c0==0:
                roots=[] if c3==0 else [-c2/(2*c3)]
            else:
                roots=np.roots([2*c3,c2,0,-c0])
            for t in roots:
                if abs(np.imag(t))<1e-8 and lo<t.real<hi:
                    best=max(best,(val(t.real),t.real,k))
    return best
def diameter(R):
    E=np.array([(R[i]+s*R[j])/2 for i,j in combinations(range(3),2) for s in [1,-1]])
    x,y,z=E.T
    A=np.c_[2*x*y,2*x*z,2*y*z,-np.ones(6)]
    B=-(E*E).sum(1)
    for _ in range(45):
        a,b,c,t=linprog([0,0,0,1],A_ub=A,b_ub=B,
                    bounds=[(-1,1)]*3+[(0,None)],method='highs').x
        G=np.array([[1,a,b],[a,1,c],[b,c,1]])
        w,v=np.linalg.eigh(G)
        if w[0]>-1e-7:break
        x,y,z=v[:,0]
        A=np.vstack([A,[-2*x*y,-2*x*z,-2*y*z,0]])
        B=np.r_[B,1.]
    return np.sqrt(t)
def section(R):
    A=np.vstack([R,-R])
    return 3/min(linprog([0,0,0,1],A_ub=np.c_[A*s,-np.ones(6)],b_ub=np.zeros(6),
                         bounds=[(1,None)]*3+[(0,None)],method='highs').fun for s in sg[:4])
def ratios(R):
    V=ps@R/4
    D=diameter(R)
    b,t,k=capped(V)
    return 2*D/3*np.array([section(R),b])
hard=[[[1,.894,-.415],[.055,-.611,.319],[.769,.366,-.957]],
      [[-.414,.61,-.019],[-.053,.598,.56],[-1,.239,.844]],
      [[.887,1,-.19],[.19,-.711,.562],[.675,.056,-.984]],
      [[-1,-.219,.965],[-.527,-.848,-.09],[-.008,.74,-.703]],
      [[1.5,1.5,0],[1,-1,1],[1,-1,-1]]]
for R in hard:print("section/cap ratio",np.round(ratios(np.array(R)),6))
rng=np.random.default_rng(2164)
rows=[]
for j in range(650):
    R=rng.normal(size=(3,3)) if j<320 else np.array(hard[j%5])+rng.normal(0,.15,(3,3))
    if abs(np.linalg.det(R))<1e-6:continue
    q=ratios(R)
    rows.append((max(q),q,R))
print("failed individual/combined", (np.array([q for b,q,R in rows])<.99999).sum(0),
      sum(b<.99999 for b,q,R in rows),len(rows))
for b,q,R in sorted(rows,key=lambda r:r[0])[:3]:
    for scale in [.08,.04,.02,.01,.004]:
        for it in range(35):
            X=R+scale*np.max(abs(R))*rng.normal(size=(3,3))
            v=ratios(X)
            if max(v)<b:b,q,R=max(v),v,X
    print("local worst",np.round(q,6))
    print(np.round(R/abs(R).max(),4))
```
