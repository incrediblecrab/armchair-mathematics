```python
import itertools as it
import numpy as np
import sympy as s
from scipy.optimize import linprog

Q, V = s.Rational, s.Matrix
r = 6
H, L, M, N = [V(x)/5 for x in [(2,12),(6,-4),(-12,-2),(4,-6)]]
D = V([16,116])/45
verts = [L,D,M,N]
lam = s.diag(1,r)
Jstar = [Q(3,8),Q(3,14),Q(1,2)]
assert all(j*(x-H) == lam*x/4 for x,j in zip([L,M,N],Jstar))
assert sum((j*(H-x) for x,j in zip([L,M,N],Jstar)),s.zeros(2,1)) == lam*H/4
assert sum((x*x.T for x in [H,L,M,N]),s.zeros(2))/4 == 2*s.eye(2)
u,v,t = s.symbols('u v t',real=True)
slacks = [4-4*u-v,4+u+4*v]
print('slack product:',s.expand(s.prod(slacks)))
assert all(f.subs({u:x[0],v:x[1]})>=0 for f in slacks for x in verts)

X, labels = [], []
for side,(a,b) in enumerate([(L,D),(M,N)]):
    d=b-a
    z=a+t*d
    w=lam*z
    polys=[('start',t),('end',t-1),('u',z[0]),('v',z[1]),
           ('tangent',d[0]*w[1]-d[1]*w[0])]
    for name,h in zip('LDMN',verts):
        polys.append(('K'+name,(z-h)[0]*w[1]-(z-h)[1]*w[0]))
    roots={}
    for name,f in polys:
        if s.expand(f)==0: continue
        for y in s.real_roots(f,t) if False else s.Poly(f,t).real_roots():
            if 0<=y<=1: roots.setdefault(y,set()).add(name)
    for y in sorted(roots):
        x=z.subs(t,y).applyfunc(s.expand)
        labels.append((side,'+'.join(sorted(roots[y]))))
        X.append(x)
        print(len(X)-1,labels[-1],'t=',y,'x=',tuple(x))

def system(X):
    n=len(X)
    pairs=list(it.combinations(range(n),2))
    C=s.zeros(2*n+3,n+len(pairs))
    for i,x in enumerate(X):
        C[2*i:2*i+2,i]=-lam*x
        C[-3,i],C[-2,i],C[-1,i]=1,x[0]**2,x[1]**2
    for j,(a,b) in enumerate(pairs,n):
        C[2*a:2*a+2,j]=X[a]-X[b]
        C[2*b:2*b+2,j]=X[b]-X[a]
    return C,V([0]*(2*n)+[1,2,2]),pairs

for tag,ids in [('rational',[i for i,x in enumerate(X) if all(y.is_Rational for y in x)]),
                ('full',list(range(len(X))))]:
    C,b,pairs=system([X[i] for i in ids])
    n=len(ids)
    A=np.array(C.evalf(),float); rhs=np.array(b,float).ravel()
    # Try all pairs. A small edge cost favors short certificates; only the
    # subsequent exact solve, not the numerical feasibility flag, is evidence.
    fit=linprog(np.r_[np.zeros(n),np.ones(len(pairs))],A_eq=A,b_eq=rhs,method='highs')
    print(tag,'LP:',fit.message)
    if fit.success:
        keep=np.flatnonzero(fit.x>1e-8).tolist()
        names=[('p',i) for i in ids]+[('J',ids[i],ids[j]) for i,j in pairs]
        print('basis',[(names[i],round(fit.x[i],8)) for i in keep])
        if all(all(y.is_Rational for y in X[j]) for i in keep for j in names[i][1:]):
            B=C[:,keep]
            val=s.linsolve((B,b))
            sol=next(iter(val))
            assert all(y>0 for y in sol) and B*V(sol)==b
            print('EXACT',list(zip([names[i] for i in keep],sol)))
    else:
        sep=linprog(np.zeros(len(rhs)),A_ub=-A.T,b_ub=np.zeros(A.shape[1]),
                    A_eq=rhs[None,:],b_eq=[-1],bounds=(None,None),method='highs')
        if sep.success: print('separator seed',np.round(sep.x,8).tolist())
```

