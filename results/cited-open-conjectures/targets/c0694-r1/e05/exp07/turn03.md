```python
from math import gcd, lcm
from fractions import Fraction
import numpy as np
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form
from scipy.optimize import linprog

# Rebuild the anchored system using the exact ten signatures from turn 2.
K=(28,4,8,2,-4,-2,-8,-28)
Z=[
 (1,7,14,14,7,14,14,1), (1,1,4,1,-1,-1,-4,-1),
 (1,1,-1,-1,1,-1,-1,1), (1,1,-2,-2,-1,2,2,-1),
 (1,1,-4,2,-1,-2,4,-1), (1,-1,6,-2,-1,-2,6,1),
 (1,-1,0,1,-1,1,0,1), (1,-1,0,-1,1,1,0,-1),
 (1,-1,-2,2,-1,2,-2,1), (1,-7,0,14,7,-14,0,-1)]
sz=(1,28,56,14,21,14,28,56,21,1)
allow={28:{28},4:{4,2,-4,-2,-8},8:{8,-4},2:{4,2,-4,-2},
       -4:{4,8,2,-4,-2},-2:{4,2,-4,-2},-8:{4,-8},-28:{-28}}
P=[(i,j) for i in range(10) for j in range(10)
   if (i==0)==(j==0) and Z[i][-1]==Z[j][-1] and (i,j)!=(1,1)]
M=[]; b=[]; labels=[]
def add(name,row,r):
    row=list(map(int,row)); d=gcd(*row)
    if d:
        assert r%d==0
        M.append([x//d for x in row]); b.append(r//d); labels.append(name)
    else:
        assert r==0
for i in range(10):
    add(("row",i),[u==i for u,v in P],sz[i])
    add(("col",i),[v==i for u,v in P],sz[i])
for a,k in enumerate(K):
    for c,h in enumerate(K):
        if h not in allow[k]:
            add((k,h),[Z[i][a]*Z[j][c] for i,j in P],0)
A=sp.Matrix(M); t=sp.Matrix(b)
rows=list(A.T.rref()[1]); B=A[rows,:]; r=t[rows,:]
assert B.rank()==A.row_join(t).rank()
def integral(v):
    return all(x.q==1 for x in v)
H=hermite_normal_form(B)
v=H.inv()*r
print("independent rows:",len(rows),"lattice index:",H.det(),
      "rhs lattice coordinates integral:",integral(v),flush=True)
if not integral(v):
    i=next(i for i,x in enumerate(v) if x.q!=1)
    y=H.inv()[i,:]
    d=lcm(*(int(x.q) for x in y))
    w=d*y
    print("mod",d,"row witness",[(labels[j],int(f)) for j,f in zip(rows,w) if f],
          "rhs residue",int((w*r)[0])%d)
    assert all(x%d==0 for x in w*B) and (w*r)[0]%d
else:
    # Rational infeasibility would be stronger than integer infeasibility.
    Af=np.array(A,dtype=float); bf=np.array(b,dtype=float)
    n=len(P)
    lp=linprog(np.zeros(n),A_eq=Af,b_eq=bf,bounds=(0,None),method="highs")
    print("nonnegative LP:",lp.message,flush=True)
    if lp.status==2:
        # Find a sparse Farkas multiplier. Trust only the final integer check.
        V=np.column_stack((Af.T,-Af.T))
        s=linprog(np.ones(2*len(b)),A_ub=-V,b_ub=np.zeros(n),
                  A_eq=np.r_[bf,-bf][None,:],b_eq=[-1],method="highs")
        assert s.success
        z=s.x[:len(b)]-s.x[len(b):]
        for cap in (1000,100000,10000000):
            q=[Fraction(float(x)).limit_denominator(cap) for x in z]
            d=lcm(*(x.denominator for x in q))
            w=sp.Matrix([int(x*d) for x in q]).T
            if min(w*A)>=0 and (w*t)[0]<0:
                w=w/gcd(*map(int,w))
                print("exact Farkas rows:",[(k,int(c)) for k,c in zip(labels,w) if c])
                print("nonzero column coefficients:",[(p,int(c)) for p,c in zip(P,w*A) if c])
                print("rhs:",(w*t)[0])
                break
        else:
            print("Farkas reconstruction failed:",z)
    elif lp.success:
        # Project the integer solution lattice onto each coordinate, then
        # compare the resulting arithmetic progression to its LP interval.
        # With the target coordinate as FIRST row, upper triangular HNF
        # exposes its period once the remaining rows are fixed.
        always=[]
        for j,p in enumerate(P):
            e=sp.zeros(1,n); e[j]=1
            L=hermite_normal_form(e.col_join(B))
            if L.cols==B.rows:
                offset=(L[0,:]*L[1:,:].inv()*r)[0]
                assert offset.q==1
                offset=int(offset); period=0
            else:
                q=L[1:,1:].inv()*r
                assert integral(q)
                period=int(L[0,0]); offset=int((L[0,1:]*q)[0])%period
            c=np.eye(1,n,j).ravel()
            lo=linprog(c,A_eq=Af,b_eq=bf,method="highs")
            hi=linprog(-c,A_eq=Af,b_eq=bf,method="highs")
            assert lo.success and hi.success
            vals=[x for x in range(min(sz[p[0]],sz[p[1]])+1)
                  if lo.fun-1e-6<=x<=-hi.fun+1e-6
                  and (x==offset if not period else (x-offset)%period==0)]
            if len(vals)<2: always.append((p,vals))
            print(p,"LP",round(lo.fun,6),round(-hi.fun,6),
                  "integer residue/period",offset,period,"#possible",len(vals))
        print("singleton or empty projections:",always)
```
