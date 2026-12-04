```python
import itertools as it, math
import sympy as S
import numpy as np
from scipy.optimize import minimize

def cyclic_setup(k):
    E=[tuple(int(i==j) for j in range(3)) for i in range(3)]
    def plus(a,b): return tuple(x+y for x,y in zip(a,b))
    def mons(n): return [(i,j,n-i-j) for i in range(n+1) for j in range(n-i+1)]
    def rot(p): i,a=p; return (i+1)%3,(a[2],a[0],a[1])
    blocks={}
    for i,a in it.product(range(3),mons(k)):
        if a[i]+a[(i+1)%3]:
            blocks.setdefault(tuple(t%2 for t in plus(E[i],a)),[]).append((i,a))
    variables={}; matrices=[]; lhs={}; rhs={}; rows=[]
    def key(i,j,a,b):return tuple(sorted((i,j))),tuple(sorted((a,b)))
    for B in blocks.values():
        M=S.zeros(len(B))
        for l,p in enumerate(B):
            for m,q in enumerate(B[:l+1]):
                i,a=p; j,b=q
                r,t=p,q; orb=[]
                for _ in range(3):
                    orb.append(tuple(sorted((r,t))))
                    r,t=rot(r),rot(t)
                z=variables.setdefault(min(orb),S.Symbol('u'+str(len(variables))))
                M[l,m]=M[m,l]=z
                h=key(i,j,a,b); lhs[h]=lhs.get(h,0)+(1 if l==m else 2)*z
        rows.extend(M*S.ones(len(B),1))
        matrices.append(M)
    for g in mons(k-1):
        w=math.factorial(k-1)//math.prod(math.factorial(t) for t in g)
        for i in range(3):
            a=plus(g,E[i])
            for j in [i,(i-1)%3]:
                h=key(j,j,a,a); rhs[h]=rhs.get(h,0)+w
            for j in range(i):
                h=key(i,j,a,plus(g,E[j]));rhs[h]=rhs.get(h,0)-2*w
    eq=[lhs.get(h,0)-rhs.get(h,0) for h in lhs.keys()|rhs.keys()]+rows
    unknown=list(variables.values())
    sol=S.linsolve(eq,unknown)
    if not sol: return None
    su=dict(zip(unknown,next(iter(sol))))
    M=[m.xreplace(su) for m in matrices]
    free=sorted(set.union(*(m.free_symbols for m in M)),key=str)
    return list(blocks.values()),M,free

for k in (3,4,5):
    out=cyclic_setup(k)
    if out is None: print(k,'inconsistent'); continue
    B,M,f=out
    Js=[next(i for i,b in enumerate(B) if len(b)==n) for n in sorted(set(map(len,B)))]
    print('k, free, block sizes',k,len(f),[len(B[i]) for i in Js])
    if k==3:
        for i in Js: print(B[i], M[i])
    funcs=[S.lambdify([f],M[i][:-1,:-1],'numpy') for i in Js]
    def cons(z):
        return np.concatenate([np.linalg.eigvalsh(F(z[:-1]))-z[-1] for F in funcs])
    res=minimize(lambda z:-z[-1],np.r_[np.zeros(len(f)),-100.],
                 constraints=[dict(type='ineq',fun=cons)],method='SLSQP',
                 options={'ftol':1e-10,'maxiter':300})
    print('margin',res.x[-1], 'residual',min(cons(res.x)), 'status',res.message)
    if k==3: print('parameters',f,res.x[:-1])
```

