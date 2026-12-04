```python
import itertools as it, math
import sympy as S
import numpy as np
from scipy.optimize import linprog

def gram(k):
    E = [tuple(int(i == j) for j in range(3)) for i in range(3)]
    def plus(a,b): return tuple(x+y for x,y in zip(a,b))
    def mons(n): return [(i,j,n-i-j) for i in range(n+1) for j in range(n-i+1)]
    def rot(p):
        i,a=p
        return (i+1)%3,(a[2],a[0],a[1])
    blocks={}
    for i,a in it.product(range(3),mons(k)):
        if a[i]+a[(i+1)%3]:
            blocks.setdefault(tuple(t%2 for t in plus(E[i],a)),[]).append((i,a))
    variables={}; mats=[]; lhs={}; rhs={}; eq=[]
    def key(i,j,a,b): return tuple(sorted((i,j))),tuple(sorted((a,b)))
    for B in blocks.values():
        M=S.zeros(len(B))
        for l,p in enumerate(B):
            for m,q in enumerate(B[:l+1]):
                i,a=p; j,b=q; r,t=p,q; orb=[]
                for _ in range(3):
                    orb.append(tuple(sorted((r,t))))
                    r,t=rot(r),rot(t)
                z=variables.setdefault(min(orb),S.Symbol('u'+str(len(variables))))
                M[l,m]=M[m,l]=z
                h=key(i,j,a,b)
                lhs[h]=lhs.get(h,0)+(1 if l==m else 2)*z
        eq.extend(M*S.ones(len(B),1))
        mats.append(M)
    for g in mons(k-1):
        w=math.factorial(k-1)//math.prod(math.factorial(t) for t in g)
        for i in range(3):
            a=plus(g,E[i])
            for j in [i,(i-1)%3]:
                h=key(j,j,a,a); rhs[h]=rhs.get(h,0)+w
            for j in range(i):
                h=key(i,j,a,plus(g,E[j]));rhs[h]=rhs.get(h,0)-2*w
    eq += [lhs.get(h,0)-rhs.get(h,0) for h in lhs.keys()|rhs.keys()]
    f=list(variables.values())
    while True:
        sol=S.linsolve(eq,f)
        if not sol: return None
        su=dict(zip(f,next(iter(sol))))
        mats=[M.xreplace(su) for M in mats]
        f=sorted(set.union(*(M.free_symbols for M in mats)),key=str)
        eq=[]
        for M in mats:
            for i,j in it.combinations(range(M.rows),2):
                if M[i,i]!=0 and (M[i,i]*M[j,j]-M[i,j]**2).expand()==0:
                    eq.extend((M[i,i]*M[:,j]-M[i,j]*M[:,i]).applyfunc(S.expand))
        eq=list({u for u in eq if u!=0})
        if not eq: break
    ans=[]
    for n in sorted(set(M.rows for M in mats)):
        M=next(M for M in mats if M.rows==n)
        parts=[M.xreplace(dict.fromkeys(f,0))]+[M.diff(z) for z in f]
        piv=S.Matrix.vstack(*parts).rref()[1]
        ans.append(M.extract(piv,piv))
    return f,ans

def search(k):
    out=gram(k)
    if out is None: print(k,'exact infeasibility after forced kernels');return
    f,M=out
    print(k,'parameters',len(f),'compressed sizes',[m.rows for m in M],flush=True)
    F=[np.array([np.array(B,dtype=float) for B in
                 [m.xreplace(dict.fromkeys(f,0))]+[m.diff(z) for z in f]]) for m in M]
    rows=[]; rhs=[]
    z=np.zeros(len(f));t=1e4
    for step in range(400):
        low=1e9
        for A in F:
            d,U=np.linalg.eigh(A[0]+np.tensordot(z,A[1:],axes=1))
            low=min(low,d[0])
            for j in np.flatnonzero(d<t+1e-8):
                v=U[:,j]; h=(A@v)@v
                rows.append(np.r_[-h[1:],1.]);rhs.append(h[0])
        if low>1e-5:
            for den in [2,3,4,6,8,12,24,48,100,1000,10000,1000000]:
                r=[S.Rational(round(v*den),den) for v in z]
                R=[m.xreplace(dict(zip(f,r))) for m in M]
                if all(m.is_positive_definite for m in R):
                    print('exact positive definite witness',list(zip(f,r)),flush=True)
                    print('leading determinants',[[m[:j,:j].det() for j in range(1,m.rows+1)] for m in R])
                    return
        res=linprog(np.r_[np.zeros(len(f)),-1],A_ub=np.asarray(rows),b_ub=rhs,
                    bounds=[(-1000,1000)]*len(f)+[(None,1000)],method='highs')
        if not res.success: print(res.message);return
        z=res.x[:-1]; t=res.x[-1]
        if t < -1e-7 or (step>5 and t-low<1e-7):
            print('numerical margin bracket',low,t); return
    print('final numerical margin bracket',low,t)
for k in (3,4,5): search(k)
```
