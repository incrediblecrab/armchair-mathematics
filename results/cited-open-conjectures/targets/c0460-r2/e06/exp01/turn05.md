```python
from math import isqrt
from fractions import Fraction as F
from collections import Counter
from time import monotonic
import numpy as np

def screen(k):
    T, K = 1000, 2*k-2
    J, top = 6*K, K+3
    u = np.array([0]+[isqrt(T*T//d) for d in range(1,top+1)], dtype=np.int64)
    y = np.maximum(0,u[2]-u-1)
    p = np.zeros_like(u)
    p[3] = 13
    p[4:] = np.minimum(2*y[3]*y[4:]//T-13,(2*y[4]*y[4:]-y[4]**2)//T)
    assert np.all(T*(p[3:,None]+p[None,3:]) <= 2*y[3:,None]*y[None,3:])
    c,b,a = np.array([(c,b,a) for c in range(2,K+3) for b in (0,1)
                      if c+b>=3 for a in sorted({0,1,2,min(3,c),c})],
                     dtype=np.int64).T
    # In each of the intervals a=0,1,2 and 3<=a<=c the scores are
    # affine, so these rows also bound all intermediate direct degrees.
    s,d = c-2,c+b
    wJ = np.where(a<3,J*a//(a+1),J+6*(a-3)*s)
    hterm = (T//2)*(J*(a-2*b)-2*wJ)
    non = (c-a)*(u[2]+1-u[d])**2+b*(T-u[d])**2
    B = (c*(u[2]+1-u[d])**2+b*(T-u[d])**2+T-1)//T
    old = J*T*(B-a*p[d])+520*hterm
    neg = -10**16

    def bound(values,D,target,trace=False):
        valid = d<=D
        # A positive zero-excess score makes this individual relaxation
        # unbounded. It does NOT make the original mixed screen unbounded.
        if np.any(values[valid & (s==0)]>0): return None
        best = np.full(K+1,neg,dtype=np.int64)
        np.maximum.at(best,s[valid],values[valid])
        atD = (d==D) & (s>0)
        if not np.any(atD): return None
        density = max(K*int(best[t])//t for t in range(1,min(K,D-2)+1))
        if density<=target and not trace: return density-target
        dp = np.zeros(K+1,dtype=np.int64)
        parent = [0]*(K+1) if trace else None
        for t in range(1,K+1):
            n = min(t,D-2)
            v = best[1:n+1]+dp[t-n:t][::-1]
            if trace:
                j = int(np.argmax(v))
                parent[t] = j+1
                dp[t] = v[j]
            else: dp[t] = np.max(v)
        ii = np.nonzero(atD)[0]
        v = values[ii]+dp[K-s[ii]]
        if not trace: return int(np.max(v))-target
        i = ii[np.argmax(v)]
        rows = [i]
        t = K-int(s[i])
        while t:
            n = parent[t]
            rows.append(np.nonzero(valid & (s==n) & (values==best[n]))[0][0])
            t -= n
        return int(np.max(v))-target, sorted(Counter((int(c[i]),int(b[i]),int(a[i])) for i in rows).items())

    stats = Counter()
    unresolved = []
    worst = None
    for D in range(3,top+1):
        tar = J*T*(480*D+520*k)
        x = bound(old,D,tar)
        assert x is not None
        if x<=0: continue
        stats["mixed_live"] += 1
        # With x_i=1/sqrt(d_i), q=floor(T/sqrt(D))/T, the prices
        # q*x_i-q*q/2 are feasible for the minimum-cost f-factor:
        # x_i*x_j minus both prices equals (x_i-q)*(x_j-q)>=0.
        # Consequently direct defect <= sum_i a_i*(x_i-q)^2.
        defect = J*(non+a*(u[d]+1-u[D])**2)
        closed = False
        for lam in (520,750,1000,250,900,625,375,125,0):
            new = defect+lam*hterm
            nt = J*T*((1000-lam)*D+lam*k)
            z = bound(new,D,nt)
            if z is not None and z<=0:
                closed = True
                stats["dual_only"] += 1
                result = F(z,J*T*T)
                break
            for j in (4,2,6,1,3,5,7):
                z = bound(j*old+(8-j)*new,D,j*tar+(8-j)*nt)
                if z is not None and z<=0:
                    closed = True
                    stats["mixed_and_dual"] += 1
                    result = F(z,8*J*T*T)
                    break
            if closed: break
        if closed:
            if worst is None or result>worst[0]: worst = result,D
        else:
            unresolved.append((D,bound(old,D,tar,trace=True)))
    return stats,worst,unresolved

start = monotonic()
totals = Counter()
for k in range(55,181):
    st,w,v = screen(k)
    totals.update(st)
    if k<=60 or k%5==0 or v:
        print("rank",k,dict(st),"largest certified upper bound among closed old-live buckets",
              (str(w[0]),w[1]) if w else None,"unresolved D",[d for d,_ in v],flush=True)
    if v:
        print("first unresolved bucket's old-score maximizer (not a graph)",v[0],
              "cumulative counts",dict(totals),flush=True)
        break
    if monotonic()-start>210:
        print("time stop after complete rank",k,"cumulative counts",dict(totals),flush=True)
        break
```
