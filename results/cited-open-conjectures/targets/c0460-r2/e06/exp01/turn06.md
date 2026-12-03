```python
from math import isqrt
from fractions import Fraction as F
from collections import Counter
from time import monotonic
import numpy as np
from scipy.optimize import linprog

# Search the whole vertex-price dual of the direct f-factor, separately
# for each (rank, maximum degree) bucket. Only integer checks certify it.
T = 1000
U = T*T

def check_rank(k):
    K, J, top = 2*k-2, 6*(2*k-2), 2*k+1
    u = np.array([0]+[isqrt(U//d) for d in range(1,top+1)],dtype=np.int64)
    y = np.maximum(0,u[2]-u-1)
    p = np.zeros_like(u)
    p[3] = 13
    p[4:] = np.minimum(2*y[3]*y[4:]//T-13,(2*y[4]*y[4:]-y[4]**2)//T)
    assert np.all(T*(p[3:,None]+p[None,3:])<=2*y[3:,None]*y[None,3:])
    c,b,a = np.array([(c,b,a) for c in range(2,K+3) for b in (0,1)
                      if c+b>=3 for a in sorted({0,1,2,min(3,c),c})],
                     dtype=np.int64).T
    s,d = c-2,c+b
    wJ = np.where(a<3,J*a//(a+1),J+6*(a-3)*s)
    hJ = J*(a-2*b)//2-wJ
    non = (c-a)*(u[2]+1-u[d])**2+b*(T-u[d])**2
    B = (c*(u[2]+1-u[d])**2+b*(T-u[d])**2+T-1)//T
    old = T*(J*(B-a*p[d])+520*hJ)
    neg = -10**16

    def upper(D,v,tar):
        valid = d<=D
        if np.any(v[valid & (s==0)]>0): return None
        M = np.full(K+1,neg,dtype=np.int64)
        np.maximum.at(M,s[valid],v[valid])
        at = (d==D)&(s>0)
        nmax = min(K,D-2)
        density = max((K*int(M[t]))//t for t in range(1,nmax+1))
        if density<=tar: return density-tar
        dp = np.zeros(K+1,dtype=np.int64)
        for t in range(1,K+1):
            n = min(nmax,t)
            dp[t] = np.max(M[1:n+1]+dp[t-n:t][::-1])
        return int(np.max(v[at]+dp[K-s[at]]))-tar

    counts = Counter()
    unresolved = []
    worst = None
    for D in range(3,top+1):
        tar = T*J*(480*D+520*k)
        old_bound = upper(D,old,tar)
        assert old_bound is not None
        if old_bound<=0: continue
        counts["old_live"] += 1
        nd = D-2
        # Variables: direct defect prices z_3,...,z_D, component mixing
        # coefficient lambda, free excess density v, forced-D offset t<=0.
        # Price z_i corresponds to the W-price (1/i-z_i)/2.
        valid = np.nonzero(d<=D)[0]
        forced = np.nonzero((d==D)&(s>0))[0]
        rows = np.concatenate((valid,forced))
        N = len(rows)
        I,L = np.triu_indices(nd,1)
        pair = (u[I+3]+1-u[L+3])**2
        A = np.zeros((N+len(I),nd+3))
        rhs = np.zeros(len(A))
        rr = np.arange(N)
        A[rr,d[rows]-3] = a[rows]
        A[rr,nd] = hJ[rows]/J
        A[rr,nd+1] = -s[rows]
        A[len(valid):N,nd+2] = -1
        rhs[:N] = -non[rows]/U - np.where(s[rows]==0,0.00005,0)
        rr = np.arange(N,len(A))
        A[rr,I] = A[rr,L] = -1
        rhs[N:] = -pair/U
        obj = np.zeros(nd+3)
        obj[nd:] = [D-k,K,1]
        sol = linprog(obj,A_ub=A,b_ub=rhs,bounds=[(0,None)]*nd+
                      [(0,1),(None,None),(None,0)],method="highs")
        if not sol.success:
            unresolved.append((D,sol.message))
            continue
        # Round and repair all prices, then discard LP density, forced
        # offset, and objective. Only re-evaluated integer bounds matter.
        z = np.maximum(0,np.rint(U*sol.x[:nd]).astype(np.int64))
        if len(I):
            z += max(0,(int(np.max(pair-z[I]-z[L]))+1)//2)
            assert np.all(z[I]+z[L]>=pair)
        lam = min(U,max(0,round(U*sol.x[nd])))
        prices = np.zeros(top+1,dtype=np.int64)
        prices[3:D+1] = z
        v = J*(non+a*prices[d])+lam*hJ
        nt = J*((U-lam)*D+lam*k)
        bd = upper(D,v,nt)
        if bd is not None and bd<=0:
            counts["price_closed"] += 1
            q = F(bd,J*U)
            if worst is None or q>worst[0]:
                worst = (q,D,lam,list(map(int,z)))
        else:
            unresolved.append((D,None if bd is None else str(F(bd,J*U)),
                               lam,list(map(int,z))))
    return counts,worst,unresolved

start = monotonic()
tot = Counter()
for k in range(55,181):
    st,w,v = check_rank(k)
    tot.update(st)
    if k<=57 or k%5==0 or k==63 or v:
        print("rank",k,dict(st),"worst old-live certificate",
              (str(w[0]),w[1:]) if w else None,"unresolved",v[:3],flush=True)
    if v or monotonic()-start>210:
        print("last rank tested",k,"unresolved count",len(v),
              "cumulative",dict(tot),"seconds",round(monotonic()-start,2))
        break
```
