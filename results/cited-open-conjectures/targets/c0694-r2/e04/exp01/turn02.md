```python
from itertools import permutations
from collections import Counter
from math import factorial, prod, gcd, lcm
import sympy as sp
from sympy.polys.matrices import DomainMatrix
from sympy.matrices.normalforms import hermite_normal_form
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp

def parts(n,k=16):
    if not n:
        yield ()
    for a in range(min(n,k),0,-1):
        for r in parts(n-a,a):
            yield (a,)+r

def z(p):
    return prod(k**v*factorial(v) for k,v in Counter(p).items())

def gaps(n,k):
    if k==0:
        if n==0: yield ()
    else:
        for i in range(n+1):
            for r in gaps(n-i,k-1):
                yield (i,)+r

def cycles(p):
    seen=set()
    for i in range(len(p)):
        if i not in seen:
            c=[]
            while i not in seen:
                seen.add(i); c.append(i); i=p[i]
            yield tuple(c)

P=list(parts(16))
sz={p:factorial(16)//z(p) for p in P}
E=sorted((p for p in P if len(p)%2==0),key=lambda p:(-sz[p],p))
D=[p for p in P if len(p)%2]
di={p:i for i,p in enumerate(D)}
M=sp.zeros(len(D),len(E))
for j,p in enumerate(E):
    for i,a in enumerate(p):
        for k in range(1,a):
            if k>a-k: break
            q=tuple(sorted(p[:i]+p[i+1:]+(k,a-k),reverse=True))
            M[di[q],j] += a if k!=a-k else a//2
        for t in range(i):
            q=tuple(sorted(p[:t]+p[t+1:i]+p[i+1:]+(a+p[t],),reverse=True))
            M[di[q],j] += a*p[t]
s=sp.Matrix([sz[p] for p in E]); b=sp.Matrix([sz[p] for p in D])
assert M*s==120*b
A,h=M.copy(),b.copy()
for p,v in [((1,)*16,1),((3,)+(1,)*13,0),((2,2)+(1,)*12,0)]:
    r=sp.zeros(1,len(E)); r[E.index(p)]=1
    A=A.col_join(r); h=h.col_join(sp.Matrix([v]))
R,piv=DomainMatrix.from_Matrix(A.row_join(h)).to_field().rref()
R=R.to_Matrix()
free=[i for i in range(len(E)) if i not in piv]
d=len(free)
C,u=sp.zeros(len(E),d),sp.zeros(len(E),1)
for k,i in enumerate(free): C[i,k]=1
for ii,i in enumerate(piv):
    u[i]=R[ii,-1]
    for k,j in enumerate(free): C[i,k]=-R[ii,j]
assert A*C==sp.zeros(A.rows,d) and A*u==h

def orbit_gcd(m):
    # For F under S_(16-m), |F|=(16-m)!/z(unmarked-only partition).
    bykey=Counter(); sums=Counter(); counts=Counter()
    for perm in permutations(range(m)):
        cyc=list(cycles(perm))
        for t in range(17-m):
            for gap in gaps(t,m):
                used=tuple(sum(1+gap[i] for i in c) for c in cyc)
                for rem in parts(16-m-t):
                    p=tuple(sorted(used+rem,reverse=True))
                    size=factorial(16-m)//z(rem)
                    bykey[p]=gcd(bykey[p],size); sums[p]+=size; counts[p]+=1
    assert sums==sz
    print("marks",m,"orbit counts even/odd",sum(counts[p] for p in E),sum(counts[p] for p in D))
    return bykey

def lattice_test(div):
    off,L=sp.zeros(d,1),sp.eye(d)
    for i in sorted(range(len(E)),key=lambda i:(16-E[i].count(1),E[i])):
        row=(C[i,:]*L)/div[i]; v=((C[i,:]*off)[0]+u[i])/div[i]
        m=lcm(*(int(sp.denom(t)) for t in [v,*row]))
        if m==1: continue
        c=[int(m*t)%m for t in row]
        rhs=-int(m*v)%m; g=gcd(m,*c)
        if rhs%g:
            print("uniform-by-cycle-type ansatz inconsistent at",tuple(t for t in E[i] if t>1),
                  "required class-count divisor",div[i],"congruence",c,rhs,m,"gcd",g)
            return
        if not any(c): continue
        T=sp.eye(d)
        for k in range(1,d):
            if not c[k]: continue
            a,b0=c[0],c[k]
            v0,v1,gg=map(int,sp.gcdex(a,b0))
            t0,t1=T[:,0],T[:,k]
            T[:,0],T[:,k]=v0*t0+v1*t1,(-b0//gg)*t0+(a//gg)*t1
            c[0],c[k]=gg,0
        mod=m//g
        zz=(rhs//g*pow(c[0]//g,-1,mod))%mod if mod>1 else 0
        L=L*T; off+=zz*L[:,0]; L[:,0]*=mod
        L=hermite_normal_form(L); off-=L*(L.inv()*off).applyfunc(sp.floor)
    V,w=C*L,u+C*off
    rows=[]; lo=[]; hi=[]
    for i in range(len(E)):
        rr=list(map(int,V[i,:])); a=max(map(abs,rr))
        if a:
            rows.append([t/a for t in rr]); lo.append(-int(w[i])/a); hi.append(int(s[i]-w[i])/a)
        elif not 0<=w[i]<=s[i]:
            print("constant class count outside bounds",E[i],w[i]); return
    res=milp(np.zeros(d),integrality=np.ones(d),bounds=Bounds(-np.inf,np.inf),
             constraints=LinearConstraint(rows,lo,hi),options={"time_limit":12})
    print("lattice feasible; bounds search:",res.message)
    if res.x is not None:
        x=w+V*sp.Matrix([round(v) for v in res.x])
        if A*x==h and all(t.is_Integer and 0<=t<=s[i] and t%div[i]==0 for i,t in enumerate(x)):
            print("EXACT UNIFORM LIFT: free counts",[int(x[i]) for i in free],
                  "5,42 counts",x[E.index((5,)+(1,)*11)],x[E.index((4,2)+(1,)*10)])
            return True

for m in (4,3,2,1):
    g=orbit_gcd(m)
    if lattice_test([sz[p]//g[p] for p in E]): break
```
