```python
from math import comb, lcm
from fractions import Fraction as R
from functools import lru_cache
from itertools import product
from collections import Counter
import sympy as S
import numpy as np
from scipy.optimize import linprog

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def rev(q):
    return (0,) + tuple((1-2*sum(q))*(-1)**i *
        sum(C(j,i)*q[j] for j in range(i,5)) for i in range(1,5))

x=S.symbols("x")
X=S.Poly(x,x,domain=S.QQ)
def gains(q):
    Q=S.Poly.from_list(q[::-1],x,domain=S.QQ)
    D=Q.diff()
    G=D*D-4
    for H in (Q,1-Q):
        F=(H-X).sqf_part()
        for u in (0,1):
            if F.eval(u)==0:
                F=F.exquo(X-u)
        F=F.exquo(F.gcd(G))
        if F.degree()==0:
            continue
        for (u,v),_ in F.intervals(inf=0,sup=1,eps=S.Rational(1,100)):
            while True:
                L=U=0
                for i in range(1,5):
                    a=i*q[i]*u**(i-1); b=i*q[i]*v**(i-1)
                    L+=min(a,b); U+=max(a,b)
                if L>2 or U < -2:
                    return True
                if -2<=L and U<=2:
                    break
                u,v=F.refine_root(u,v,steps=4)
    return False

# Eliminate diagonal-sum equalities. On the (i,j) cell let the
# acceptance fraction be c + V*z, with z the free aggregate coefficients.
@lru_cache(None)
def system(n,a):
    b=n-a
    groups=[[(s,k-s) for s in range(max(0,k-b),min(k,a)+1)] for k in (2,3,4)]
    rows=[]
    for i,j in product(range(a+1),range(b+1)):
        def h(st):
            s,t=st
            return R(C(i,s)*C(j,t),C(a,s)*C(b,t))
        base=[h(g[0]) for g in groups]
        V=tuple(h(st)-v for g,v in zip(groups,base) for st in g[1:])
        rows.append((i,j,base,V))
    return rows

def certificate(q,n,limited=False):
    vr=[]; rhs=[]; labels=[]
    for i,j,base,V in system(n,q[1]):
        if limited and i*j and (q[1]-i)*(n-q[1]-j):
            continue
        c=i+sum(b*t for b,t in zip(base,q[2:]))
        for sg,b in ((1,1-c),(-1,c)):
            vr.append(tuple(sg*t for t in V))
            rhs.append(b)
            labels.append((i,j,sg))
    D=len(vr[0])
    A=np.asarray(vr,dtype=float)
    obj=np.asarray(rhs,dtype=float)
    eq=np.vstack((A.T,np.ones(len(vr))))
    # The numerical LP is used solely to suggest a support.
    sol=linprog(obj,A_eq=eq,b_eq=[0]*D+[1],bounds=(0,None),method="highs-ds",
                options={"dual_feasibility_tolerance":1e-9,"primal_feasibility_tolerance":1e-9})
    if not sol.success or sol.fun>=-1e-9:
        return None
    for tol in (1e-9,1e-12,0):
        I=np.flatnonzero(sol.x>tol)
        M=S.Matrix([list(vr[idx]) + [1] for idx in I]).T
        try:
            w,params=M.gauss_jordan_solve(S.Matrix([0]*D+[1]))
        except ValueError:
            continue
        w=[R(z.subs({t:0 for t in params})) for z in w]
        if min(w)<0 or sum(t*rhs[idx] for idx,t in zip(I,w))>=0:
            continue
        den=lcm(*(t.denominator for t in w))
        W=[int(t*den) for t in w]
        assert all(sum(t*vr[idx][k] for idx,t in zip(I,W))==0 for k in range(D))
        bound=sum(t*rhs[idx] for idx,t in zip(I,W))
        assert min(W)>=0 and bound<0
        return [(labels[idx],t) for idx,t in zip(I,W) if t],bound
    return None

n=32
stats=Counter()
sizes=Counter()
for a,e,v in product(range(n+1),(0,1),range(n+1)):
    slope=(2*e-1)*v
    base=(0,a,3*e-2*a-slope,a+slope-2*e,0)
    # The top-level Parseval term alone implies |k| <= 64.
    lo,hi=-64,64
    for j in range(n+1):
        z=sum(c*C(n-i,j-i) for i,c in enumerate(base))
        h=C(n-4,j-2)
        if h:
            lo=max(lo,-(z//h))
            hi=min(hi,(C(n,j)-z)//h)
        elif not 0<=z<=C(n,j):
            lo,hi=1,0
            break
    for k in range(lo,hi+1):
        q=(0,a,base[2]+k,base[3]-2*k,k)
        if not k or q>rev(q):
            continue
        stats["count feasible"]+=1
        w=[sum((-1)**j*C(i,j)*2**(4-i)*q[i] for i in range(j,5)) for j in range(5)]
        if sum(map(abs,w[1:]))>w[0]*(16-w[0]):
            continue
        stats["count and integer Parseval feasible"]+=1
        if not gains(q):
            continue
        stats["also exactly gaining"]+=1
        cert=None
        for limited in (True,False):
            for vq in dict.fromkeys((q,rev(q))):
                cert=certificate(vq,n,limited)
                if cert:
                    break
            if cert:
                break
        assert cert is not None, q
        stats["exact Farkas contradiction"]+=1
        stats["only boundary cells needed"]+=int(limited)
        sizes[len(cert[0])]+=1
print(stats)
print("exact dual support sizes",sizes)

q=(0,7,-17,10,1)
for limited,vq in product((True,False),(q,rev(q))):
    cert=certificate(vq,13,limited)
    if cert:
        print("13-bit certificate: normalized q =",vq,
              "cells (i,j,+1 for upper/-1 for lower), integer multipliers =",cert[0],
              "combined right-hand side =",cert[1])
        break
else:
    raise AssertionError("no exact targeted certificate")
```
