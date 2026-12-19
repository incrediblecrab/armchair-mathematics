```python
from functools import cache
from itertools import accumulate
from math import comb, isqrt
from fractions import Fraction
import numpy as np

@cache
def tails(m):
    return tuple(accumulate(comb(m,k) for k in range(m+1)))

def L(m,k):
    return tails(m)[min(m,k)] if k >= 0 else 0

@cache
def K(m,t):
    if m < t:
        return 0
    e = (m-t) % 2
    return L(m-e,(m-e-t)//2) << e

@cache
def bench(n,p,q):
    vals = [(K(m,p)*K(n-m,q),m) for m in range(p,n-q+1)]
    z = max(s for s,m in vals)
    return z, tuple(m for s,m in vals if s == z)

def states(H,d,reduced):
    if not reduced or d == 0:
        return range(d+1)
    # u=H-2R_i. When u has the wrong parity, u->u-1 preserves the
    # upper-rank floor and improves the lower one. For odd H, u=0->1
    # instead improves the upper floor. Keep the forced midpoint fixed.
    # This map preserves monotonicity and outward increments of at most 2.
    return range(H%2,d+1,2)

def dp(p,q,a,c,b,reduced=True,trace=False):
    A,H = a-p,b-q
    D = None
    hist = []
    for i in range(c//2,-1,-1):
        j,d = c-i,c-2*i
        U,V = states(A,d,reduced),states(H,d,reduced)
        def vec(m,h,us,sgn):
            return np.array([L(m,(h+sgn*u)//2) for u in us],dtype=object)
        S = np.outer(vec(a,A,U,-1),vec(b,H,V,1))
        if i != j:
            S += np.outer(vec(a,A,U,1),vec(b,H,V,-1))
        S *= comb(c,i)
        if D is not None:
            r,s = D.shape
            nr,ns = S.shape
            P = np.zeros((nr,s),dtype=object)
            for k in range(nr-r+1):
                np.maximum(P[k:k+r],D,out=P[k:k+r])
            Q = np.zeros_like(S)
            for k in range(ns-s+1):
                np.maximum(Q[:,k:k+s],P,out=Q[:,k:k+s])
            S += Q
        D = S
        if trace:
            hist.append((U,V,D))
    if trace:
        return hist
    return D.max(), max(D[0,:].max(),D[:,0].max())

def certify(p,q,a,c,b):
    hist = dp(p,q,a,c,b,trace=True)
    U,V,D = hist[-1]
    k,l = np.unravel_index(D.argmax(),D.shape)
    u,v = U[k],V[l]
    R,T = [0]*(c+1),[0]*(c+1)
    for i in range(c//2+1):
        j = c-i
        R[i],R[j] = a-p-u,a-p+u
        T[i],T[j] = b-q-v,b-q+v
        if i < c//2:
            U,V,P = hist[-2-i]
            _,u,v = max((P[k,l],s,t) for k,s in enumerate(U) if 0<=u-s<=2
                                    for l,t in enumerate(V) if 0<=v-t<=2)
    x = [min(a,r//2) for r in R]
    y = [min(b,s//2) for s in reversed(T)]
    active = [i for i in range(c+1) if min(x[i],y[i])>=0]
    size = sum(comb(c,i)*L(a,x[i])*L(b,y[i]) for i in active)
    mi = min(max(0,a-x[i]-x[j])+max(0,i+j-c) for i in active for j in active)
    mo = min(max(0,b-y[i]-y[j])+max(0,c-i-j) for i in active for j in active)
    prod,splits = bench(a+b+c,p,q)
    assert size == D.max() and mi >= p and mo >= q and size > prod
    return (p,q,a,c,b,R,T,size,mi,mo,prod,splits)

def scan():
    checks = 0
    for a in range(2,7):
        for b in range(2,7):
            for p in range(2,a+1):
                for q in range(2,b+1):
                    for c in range(1,9):
                        assert dp(p,q,a,c,b)[0] == dp(p,q,a,c,b,False)[0]
                        checks += 1
    print("full vs reduced DP checks:",checks,flush=True)
    first_extra = closest_extra = closest_loss = None
    total = [0]*5
    for n in (63,96,129,192,257):
        count = [0]*5
        ts = sorted({2,3,isqrt(n),n//8,n//4,n//2-2})
        for p in ts:
            for q in ts:
                if p>q:
                    continue
                z,splits = bench(n,p,q)
                m = splits[len(splits)//2]
                for c in sorted({3,8,15,32,63,96,min(127,n-p-q)}):
                    lo,hi = p,n-q-c
                    if hi<lo or c<1:
                        continue
                    def endpoints(a):
                        b=n-c-a
                        return K(a,p)*K(b+c,q),K(a+c,p)*K(b,q)
                    # Search around the crossover of endpoint products in
                    # each parity, plus balanced, endpoint and boundary splits.
                    cand = {lo,hi,m,m-c,m-c//2,m-(c+1)//2}
                    for e in range(2):
                        choices = range(lo+(e-lo)%2,hi+1,2)
                        if choices:
                            cross = min(choices,key=lambda a:abs(
                                endpoints(a)[0]-endpoints(a)[1]))
                            cand.update((cross-2,cross,cross+2))
                    for a in sorted(cand):
                        if not lo<=a<=hi:
                            continue
                        b=n-c-a
                        s,one_minimal = dp(p,q,a,c,b)
                        end = max(endpoints(a))
                        if s>z:
                            print("WIN p,q,a,c,b,2R,2T,size,minI,minO,B,splits",
                                  certify(p,q,a,c,b),flush=True)
                            return
                        extra = s>one_minimal
                        item = (n,p,q,a,c,b,s,one_minimal,end,z)
                        for k,val in enumerate((1,s==z,s>end,extra,extra and s==z)):
                            count[k] += int(val)
                        if extra:
                            if first_extra is None or item<first_extra:
                                first_extra=item
                            if closest_extra is None or s*closest_extra[-1]>closest_extra[6]*z:
                                closest_extra=item
                        if s<z and (closest_loss is None or s*closest_loss[-1]>closest_loss[6]*z):
                            closest_loss=item
        print("n",n,"tested,tie_B,beat_endpoints,both_beyond_parity_minimum,both_and_tie:",
              count,flush=True)
        total = [x+y for x,y in zip(total,count)]
    print("total",total)
    print("rows: n,p,q,a,c,b,DP,one_parity_minimal,endpoint,B")
    print("first needing two paths beyond parity minimum",first_extra)
    print("closest such case",closest_extra)
    print("closest strict loss",closest_loss)
    if closest_loss:
        print("closest strict ratio",Fraction(closest_loss[6],closest_loss[-1]))

scan()
```
