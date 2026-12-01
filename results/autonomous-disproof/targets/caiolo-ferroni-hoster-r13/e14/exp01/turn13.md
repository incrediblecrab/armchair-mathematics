```python
from fractions import Fraction as F
from math import comb, factorial
from functools import reduce
from itertools import combinations
import sympy as sp

# Quantify the rank-5 and rank-6 separator margins for arbitrary sums of
# profiles, not just individual flags. Normalize A+Bz+Cz^2 to B=1.
# For any convex combination (a,c) of (A/B,C/B), the ratio is 1/(4ac).
def prefixes(R,budget=4):
    if not R:
        yield ()
    else:
        for a in range(1,budget+2):
            for d in prefixes(R-1,budget-a+1):
                yield (a,)+d

def rows(d):
    D=T=[(0,0,0)]*d[0]+[(factorial(d[0]),0,0)]
    for a in d[1:]:
        U,V=[(0,0,0)]*a,[(0,0,0)]*a
        for j in range(len(T)):
            w=factorial(a)*comb(j+a-1,a-1)
            U.append(tuple(U[-1][i]+w*T[j][i] for i in range(3)))
            V.append(tuple(V[-1][i]+w*(T[j][i]+(D[-1][i-1]-D[j][i-1] if i else 0))
                           for i in range(3)))
        D,T=U,V
    return T

def hull(points):
    def turn(p,q,r):
        return (q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0])
    def chain(P):
        h=[]
        for p in P:
            while len(h)>1 and turn(h[-2],h[-1],p)<=0:
                h.pop()
            h.append(p)
        return h[:-1]
    P=sorted(set(points))
    return chain(P)+chain(P[::-1])

def opt(points):
    H=hull(points)
    best=None
    for p,q in zip(H,H[1:]+H[:1]):
        da,dc=q[0]-p[0],q[1]-p[1]
        ts=[F(0),F(1)]
        if da*dc<0:
            t=-(da*p[1]+dc*p[0])/(2*da*dc)
            if 0<t<1:
                ts.append(t)
        for t in ts:
            a,c=p[0]+t*da,p[1]+t*dc
            if best is None or a*c>best[0]:
                best=(a*c,a,c,p,q,t)
    return best

u=sp.Symbol("u")
for r in (5,6):
    allrows={}
    endpoints={}
    basis={}
    for d in prefixes(r-1):
        T=rows(d)
        L=len(T)-1
        W=[tuple(sum(comb(j+1,k+1)*T[j][i] for j in range(k,L+1))
                 for i in range(3)) for k in range(L+1)]
        allrows[d]=W
        for k,(A,B,C) in enumerate(W):
            assert min(A,B,C)>0
            P=F(A,B),F(C,B)
            basis[P]=(d,k,L)
            if k in (0,L):
                endpoints[P]=(d,2 if k==0 else "infinity")
    bmax,*_=opt(basis)
    mx,a,c,p,q,t=opt(endpoints)
    unresolved=[]
    isolated=0
    for d,W in allrows.items():
        # This is the tangent supporting ac=mx at (a,c). If the
        # binomial basis does not suffice, convert to Q[u], u=m-2,
        # isolate every nonnegative root, then test adjacent integers.
        coef=[2*mx*B-c*A-a*C for A,B,C in W]
        if min(coef)>=0:
            continue
        poly=sp.Poly(0,u,domain=sp.QQ)
        binom=sp.Poly(1,u,domain=sp.QQ)
        for k,v in enumerate(coef):
            poly+=v*binom
            binom=(binom*sp.Poly(u-k,u,domain=sp.QQ)).mul_ground(sp.Rational(1,k+1))
        if poly.is_zero:
            continue
        boxes=poly.intervals(inf=0,eps=sp.Rational(1,8))
        check={0}
        for (lo,hi),_ in boxes:
            check.update(range(max(0,int(sp.floor(lo))-1),int(sp.ceiling(hi))+2))
        isolated+=1
        if poly.LC()<0 or any(poly.eval(j)<0 for j in check):
            unresolved.append(d)
    print("r",r,"binomial hull ratio bound",1/(4*bmax),
          "endpoint hull ratio",1/(4*mx),"tangent point",(str(a),str(c)),
          "mixing endpoints",(endpoints[p],endpoints[q]),"weight on second",str(t),
          "profiles needing isolation",isolated,"endpoint bound failures",unresolved[:4],
          flush=True)
    if not unresolved:
        assert p[0]*(1-t)+q[0]*t==a and p[1]*(1-t)+q[1]*t==c
        print("sharp infimum over arbitrary nonnegative profile sums",1/(4*mx),
              "squared magnitude of optimal separator",a/c,flush=True)
```
