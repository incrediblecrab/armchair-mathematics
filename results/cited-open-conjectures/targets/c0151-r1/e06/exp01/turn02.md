```python
from fractions import Fraction as F
from itertools import product
from math import gcd
import numpy as np
import sympy as S
from scipy.optimize import linprog

# Work with y=3x and f(y)=9p(y/3)=y^2 H(y); the trace budget is 4.
# H=(1+y)^2(1/9+(y-2)(a+b*y+c*y^2+d*y^3)).
R=[]
def add(name,v):
    v=tuple(map(F,v))
    if any(v[1:]) or v[0]<0:
        R.append((name,v))
def H(y):
    y=F(y)
    return [(1+y)**2/9]+[(1+y)**2*(y-2)*y**j for j in range(4)]
def point(y):
    v=H(y)
    v[0]-=int(y>=0)
    add(('point',y),v)
def trrow(name,m):
    def B(j): return m[2+j]+2*m[3+j]+m[4+j]
    add(name,[4-B(0)/9]+[2*B(j)-B(j+1) for j in range(4)])
def tri(w,e):
    # e are edge-retention probabilities for edges 01,12,20.
    a,b,c=(F(x,sum(w)) for x in w)
    u,v,z=map(F,e)
    U=9*(a*b*u*u+b*c*v*v+c*a*z*z)
    V=54*a*b*c*u*v*z
    m=[3,0,2*U]
    for k in range(3,9): m.append(U*m[k-2]+V*m[k-3])
    m[2]=18*(a*b*u+b*c*v+c*a*z)
    return m

def check(label):
    D=np.array([[float(z) for z in r] for _,r in R])
    D/=np.maximum(np.abs(D[:,1:]).max(axis=1),1)[:,None]
    res=linprog([0]*4,A_ub=-D[:,1:],b_ub=D[:,0],bounds=[(None,None)]*4,method='highs')
    print(label,len(R),res.message,flush=True)
    if res.success:
        print(' a=',res.x,flush=True)
        return True
    if res.status!=2: return False
    dual=linprog(D[:,0],A_eq=np.vstack((np.ones(len(R)),D[:,1:].T)),
                 b_eq=[1,0,0,0,0],bounds=(0,None),method='highs')
    ids=np.flatnonzero(dual.x>1e-10)
    mat=S.Matrix([[1]*len(ids)]+[[R[i][1][j] for i in ids] for j in range(1,5)])
    vs=next(iter(S.linsolve((mat,S.Matrix([1,0,0,0,0])))))
    print('EXACT DUAL:',[(R[i][0],str(v)) for i,v in zip(ids,vs)])
    print('constant',sum(v*R[i][1][0] for i,v in zip(ids,vs)), 'positive',all(v>0 for v in vs))
    return False

for den in (2,3,4,8,16,30,60):
    for i in range(-3*den//2,2*den+1):
        if F(i,den)>=F(-3,2) and gcd(i,den)==1: point(F(i,den))
one=(1,1,1)
for n in range(2,27):
    for c in range(n//3+1):
        for b in range(max(1,c),(n-c)//2+1):
            w=(n-b-c,b,c)
            if gcd(gcd(*w[:2]),c)==1: trrow(('complete',w),tri(w,one))

y=S.symbols('y')
fs=[y**2*(1+y)**2/9]+[y**(2+j)*(1+y)**2*(y-2) for j in range(4)]
add('H left slope at 2',[-S.diff(g/y**2,y).subs(y,2) for g in fs])
add('uniform thinning tangent',[2*g.diff(y).subs(y,2)-6*v for g,v in zip(fs,H(0))])
# For part masses (1/3+t,1/3-t,1/3), the eigenvalues of 3A/n
# have expansions 2-4t^2+O(t^4), -1 +/- sqrt(3)t+O(t^2).
add('part imbalance tangent',[4*g.diff(y).subs(y,2)-3*g.diff(y,2).subs(y,-1) for g in fs])

ok=check('complete')
if ok:
    for den in (2,3,4,5,8,12,20,30,60):
        for i in range(1,den):
            if gcd(i,den)==1:
                e=(F(i,den),)*3
                trrow(('uniform thinning',e[0]),tri(one,e))
    ok=check('uniform thinning')
if ok:
    for den in (2,3,4,5,6,8):
        for i in range(den+1):
            for j in range(i,den+1):
                for k in range(j,den+1):
                    if gcd(gcd(gcd(i,j),k),den)!=1: continue
                    e=tuple(F(z,den) for z in (i,j,k))
                    trrow(('equal parts',e),tri(one,e))
    ok=check('asymmetric thinning, equal parts')
if ok:
    for w in [(2,1,1),(3,2,1),(3,2,2),(4,3,2),(5,5,1),(5,4,1),(5,3,1),(4,4,3),(8,7,6),(8,8,1)]:
        for i,j,k in product(range(5),repeat=3):
            e=tuple(F(z,4) for z in (i,j,k))
            trrow(('weighted thinning',w,e),tri(w,e))
    ok=check('asymmetric thinning, unequal parts')
```

