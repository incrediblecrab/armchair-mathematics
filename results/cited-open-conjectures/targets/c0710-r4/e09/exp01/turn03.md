```python
from itertools import combinations
from functools import lru_cache
from math import gcd, prod
from fractions import Fraction as F
from collections import Counter

S=(0,3,4,10,13)
# Use the four maps with a common pole divisor (r_0=0).
M=[]
for D in combinations(S,4):
    if D[0]: continue
    K=prod(D[1:]); C=K//D[1]
    _,B,H=sorted(C-K//i for i in D[1:])
    M.append((K,C,B,H))

def f2(X,Z,B,H):
    return (X*X-B*H*Z*Z)**2,4*X*Z*(X-B*Z)*(X-H*Z)

def f3(X,Z,B,H):
    a,b=-(B+H),B*H
    d=3*X**4+4*a*X**3*Z+6*b*X**2*Z**2-b*b*Z**4
    v=X**6+2*a*X**5*Z+5*b*X**4*Z**2-5*b*b*X**2*Z**4-2*a*b*b*X*Z**5-b**3*Z**6
    return X*d*d-8*X*(X-B*Z)*(X-H*Z)*v,Z*d*d

def correction(X,Z,B,H,p,k):
    # Computes lim 4^-n min(v_p(X_n),v_p(Z_n)), starting with
    # raw homogeneous coordinates, not necessarily primitive.
    cost=F(0); degree=1
    for m in (2,2,2,3,2,2,3,2):
        mod=p**k
        X%=mod; Z%=mod
        while X%p==Z%p==0:
            k-=1
            if k<=0: return None
            X//=p; Z//=p
            cost+=F(1,degree)
        U,V=f2(X,Z,B,H)
        if U%p or V%p:
            # Good (nonsingular) reduction; every doubling is primitive.
            return cost
        if m==2: X,Z=U,V
        else: X,Z=f3(X,Z,B,H)
        degree*=m*m
    raise ArithmeticError(("component not cleared",p,B,H))

@lru_cache(None)
def units(p):
    if p==2: return (1,3,5,7)
    return (1,next(z for z in range(2,p) if pow(z,(p-1)//2,p)!=1))

def maybe_square(n,p,k):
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
        A,Q=(1,t) if affine else (t,1)
        if not any(all(maybe_square(l*(A+i*Q),p,k) for i in S)
                   for l in units(p)): continue
        cs=tuple(correction(C*A+K*Q,A,B,H,p,k) for K,C,B,H in M)
        if None not in cs:
            found.add(cs); depth[k]+=1
        else:
            assert k<16,(p,A,Q,k)
            todo.extend((affine,t+j*p**k,k+1) for j in range(p))
    return sorted(found),dict(sorted(depth.items()))

for p in (2,3,5,7,13):
    cs,ds=profiles(p)
    print("l",p,"certified covering leaves by depth",ds,"possible correction vectors",
          [tuple(map(str,c)) for c in cs])
    print("constant vector",[str(correction(C,1,B,H,p,30)) for K,C,B,H in M])

for p in (11,19):
    for K,C,B,H in M:
        order=1+sum(sum(y*y%p==x*(x-B)*(x-H)%p for y in range(p)) for x in range(p))
        print("QC prime",p,"roots",(0,B,H),"order",order,"trace",p+1-order)
```
