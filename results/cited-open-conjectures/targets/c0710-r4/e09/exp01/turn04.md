```python
from itertools import combinations
from math import prod
from fractions import Fraction as F
from collections import Counter
from sympy.polys.rings import ring
from sympy import ZZ

S=(0,3,4,10,13)
M=[]
for D in combinations(S,4):
    if D[0]: continue
    K=prod(D[1:]); C=K//D[1]
    _,B,H=sorted(C-K//i for i in D[1:])
    M.append((K,C,B,H))

R,u=ring("u",ZZ)
def two(X,Z,B,H):
    return (X**2-B*H*Z**2)**2,4*X*Z*(X-B*Z)*(X-H*Z)
def three(X,Z,B,H):
    a,b=-(B+H),B*H
    d=3*X**4+4*a*X**3*Z+6*b*X**2*Z**2-b*b*Z**4
    v=X**6+2*a*X**5*Z+5*b*X**4*Z**2-5*b*b*X**2*Z**4-2*a*b*b*X*Z**5-b**3*Z**6
    return X*d*d-8*X*(X-B*Z)*(X-H*Z)*v,Z*d*d

def constant_mod(f,p):
    return all(not i or not c%p for (i,),c in f.items())
def correction(X,Z,B,H,p):
    # Polynomials in the free disk variable u, not truncated residues.
    cost=F(0); deg=1
    for m in (2,3,2,2,3,2):
        while all(not c%p for f in (X,Z) for c in f.values()):
            X=X.quo_ground(p); Z=Z.quo_ground(p)
            cost+=F(1,deg)
        if not all(constant_mod(f,p) for f in (X,Z)): return None
        x,z=X.get((0,),0),Z.get((0,),0)
        if any(v%p for v in two(x,z,B,H)): return cost
        X,Z=(two if m==2 else three)(X,Z,B,H)
        deg*=m*m
    raise ArithmeticError((p,B,H))

def units(p):
    if p==2: return (1,3,5,7)
    return (1,next(z for z in range(2,p) if pow(z,(p-1)//2,p)!=1))
def maybe(n,p,k):
    n%=p**k
    if not n: return True
    v=0
    while n%p==0: n//=p; v+=1
    if v%2: return False
    if p==2: return n%(2**min(3,k-v))==1
    return pow(n,(p-1)//2,p)==1
def profiles(p):
    todo=[(True,t,1) for t in range(p)]+[(False,0,1)]
    found=set(); depth=Counter()
    while todo:
        affine,t,k=todo.pop()
        a,q=(1,t) if affine else (t,1)
        if not any(all(maybe(l*(a+i*q),p,k) for i in S) for l in units(p)): continue
        T=t+p**k*u
        A,Q=(R.one,T) if affine else (T,R.one)
        cs=tuple(correction(C*A+K*Q,A,B,H,p) for K,C,B,H in M)
        if None not in cs:
            found.add(cs); depth[k]+=1
        else:
            assert k<10,(p,a,q,k)
            todo.extend((affine,t+j*p**k,k+1) for j in range(p))
    return sorted(found),dict(sorted(depth.items()))

for p in (2,3,5,7,13):
    cs,ds=profiles(p)
    print("l",p,"cover by depth",ds,"possible correction vectors",
          [tuple(map(str,c)) for c in cs],flush=True)

for p in (11,19):
    for K,C,B,H in M:
        order=1+sum(sum(y*y%p==x*(x-B)*(x-H)%p for y in range(p)) for x in range(p))
        print("QC prime",p,"roots",(0,B,H),"order",order,"trace",p+1-order)
```
