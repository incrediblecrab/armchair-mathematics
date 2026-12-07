```python
import sympy as s
import numpy as np
from scipy.optimize import linprog
from itertools import combinations

Q = s.Rational
e, z = s.symbols("e z")
h, x, y = (Q(1,2),-Q(1,2)), (s.S.One,s.S.One), (-s.S.One,Q(1,7))
target = (Q(2,3),Q(2,7))

def side_polys(V):
    out = []
    for i, a in enumerate(V):
        b = V[(i+1)%len(V)]
        du,dv = b[0]-a[0],b[1]-a[1]
        u,v = a[0]+z*du,a[1]+z*dv
        polys = [('u',u),('v',v),('n',dv*u-du*(3-e)*v)]
        polys += [(f'K{j}',(3-e)*(u-H)*v-u*(v-I)) for j,(H,I) in enumerate(V)]
        for label,f in polys:
            p = s.Poly(f,z)
            if p.degree() > 0:
                out.append((i,label,p))
    return out

def stable_sample(polys):
    # No root changes membership or becomes nonreal up to this epsilon.
    bound = Q(1,8)
    for _,_,p in polys:
        events = [p.LC(),p.eval(0),p.eval(1)]
        if p.degree()==2:
            events.append(p.discriminant())
        for f in events:
            coeff = s.Poly(f,e).all_coeffs()[::-1]
            nz = [j for j,c in enumerate(coeff) if c]
            if not nz: continue
            j = nz[0]
            tail = sum(abs(c) for c in coeff[j+1:])
            if tail: bound = min(bound,abs(coeff[j])/(2*tail))
    return bound

def roots_ordered(p,eps):
    cs = [c.subs(e,eps) for c in p.all_coeffs()]
    if len(cs)==2:
        a,b = cs
        assert a != 0
        return [-b/a]
    a,b,c = cs
    assert a != 0
    D = b*b-4*a*c
    if D < 0: return []
    # Keep the two branch labels even if they coincide at the limit.
    return [(-b+k*s.sqrt(D))/(2*a) for k in (-1,1)]

def dictionary(V,limit,eps=None):
    polys=side_polys(V)
    if eps is None: eps=stable_sample(polys)
    S={v:[f'V{i}'] for i,v in enumerate(V)}
    for i,label,p in polys:
        rs = roots_ordered(p,eps)
        if not rs: continue
        ls = roots_ordered(p,0) if limit else rs
        a,b=V[i],V[(i+1)%len(V)]
        for k,t in enumerate(rs):
            if 0 <= t <= 1:
                loc=ls[k]
                w=tuple(s.expand(a[j]+loc*(b[j]-a[j])) for j in range(2))
                S.setdefault(w,[]).append(f'E{i}:{label}:{k}')
    return S,eps

def maxratio(S,r,target):
    X=np.array(list(S),dtype=float)
    n=len(X); pairs=list(combinations(range(n),2)); m=n+len(pairs)+1
    M=np.zeros((2*n+1,m)); M[-1,:n]=1
    for i,(u,v) in enumerate(X):
        M[2*i:2*i+2,i]=[-u,-float(r)*v]
    for j,(i,k) in enumerate(pairs,n):
        M[2*i:2*i+2,j]=X[i]-X[k]
        M[2*k:2*k+2,j]=X[k]-X[i]
    G=np.zeros((2,m)); G[:,:n]=-(X**2).T/np.array(target,dtype=float)[:,None]; G[:,-1]=1
    c=np.zeros(m); c[-1]=-1
    res=linprog(c,A_eq=M,b_eq=np.r_[np.zeros(2*n),1],A_ub=G,b_ub=[0,0],
                method='highs-ds',options={'primal_feasibility_tolerance':1e-9,
                                           'dual_feasibility_tolerance':1e-9})
    if not res.success:
        print(res.message); return
    print("screen ratio",format(-res.fun,'.12g'),"normalized support weights",-res.ineqlin.marginals)
    print("masses",[(i,round(p,10)) for i,p in enumerate(res.x[:n]) if p>1e-8])
    print("cables",[(i,k,round(j,10)) for (i,k),j in zip(pairs,res.x[n:-1]) if j>1e-8])

for d in (Q(1,8),Q(1,16),Q(1,32)):
    V=[h,(1+d,1-3*d),(1-d,1+3*d),y]
    S,eps=dictionary(V,True)
    print("\ndelta",d,"one-sided branch sample",eps,"distinct limit sites",len(S))
    for j,(w,labels) in enumerate(S.items()): print(j,w,','.join(labels))
    maxratio(S,3,target)
    eps=min(eps,Q(1,4096))
    T,_=dictionary(V,False,eps)
    print("actual epsilon",eps,"distinct sites",len(T))
    for j,(w,labels) in enumerate(T.items()):
        print(j,','.join(labels),end='; ')
    print()
    maxratio(T,3-eps,target)
```
