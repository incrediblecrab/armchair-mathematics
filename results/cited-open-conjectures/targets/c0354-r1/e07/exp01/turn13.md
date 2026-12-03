```python
from math import comb
from fractions import Fraction
from collections import Counter
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

P = 2470802868028531
start = monotonic()

def test(cuts):
    ends = np.array(sorted({0, 30, 62, *cuts}), dtype=np.int16)
    lens = np.diff(ends)
    A = np.indices(tuple(int(k)+1 for k in lens), dtype=np.int16).reshape(len(lens), -1).T
    H = np.cumsum(A, axis=1, dtype=np.int16)
    r = H[:, -1]
    d = np.maximum(21, r-10) - H[:, list(ends[1:]).index(30)]
    w = np.ones(len(d), np.int64)
    for j,k in enumerate(lens):
        w *= np.array([comb(int(k), t) for t in range(int(k)+1)], np.int64)[A[:,j]]
    selfok = np.zeros(len(d), bool)
    for k in cuts:
        selfok |= 2*H[:,list(ends[1:]).index(k)]-k >= np.maximum(12,2*r-50)
    prod = d<=0
    assert int(w[prod].sum())==P
    out = selfok & (d>0) & (d<=2) & (r>=29) & (r<=33)
    O, h, rr, W = A[out], H[out], r[out], w[out]
    n = len(W)
    def fail(J,s):
        t = np.maximum(12,rr[:,None]+s-50)
        F = np.ones(t.shape,bool)
        for j,k in enumerate(ends[1:]):
            F &= h[:,None,j]+J[:,j]-k<t
        return F
    F = fail(H[prod],r[prod])
    keep = F.any(axis=0)
    F, cops, weight = F[:,keep], A[prod][keep], w[prod][keep]
    I,J = np.where(np.triu(fail(h,rr),1))
    crit = np.maximum(12,rr[I]+rr[J]-50)
    before = np.column_stack((np.zeros(n,np.int16),h[:,:-1]))
    margin = crit[:,None] - (before[I]+before[J]-ends[:-1])

    # Conditional on a uniform product mask B in a profile, sample two
    # outsider masks i,j. In each interval first fill its B-complement,
    # then its B-points. Within each of these parts use the first positions
    # of a random permutation for i, the last positions for j. Each outsider
    # is uniform in its own profile, and both individually fail with B
    # whenever their endpoint tests fail (the excess is interval-monotone).
    # For their mutual test, the excess above its value at interval start
    # is at most the number of COMMON ones in that interval. Under this
    # coupling that count is exactly the sum of the two forced overlaps.
    # A successful pair lets the same deletion pay TWO selected fractions:
    # they cannot both be selected, but either selection forces B deleted.
    sig = Counter()
    for col,(c,v) in enumerate(zip(cops,weight)):
        elig = F[:,col]
        pairs = np.flatnonzero(elig[I] & elig[J])
        if len(pairs):
            free = lens-c
            a = np.minimum(O,free)
            b = O-a
            ii,jj = I[pairs],J[pairs]
            peaks = np.maximum(0,a[ii]+a[jj]-free)+np.maximum(0,b[ii]+b[jj]-c)
            pairs = pairs[np.all(peaks<margin[pairs],axis=1)]
        key = (np.packbits(elig).tobytes(), pairs.astype(np.int32).tobytes())
        sig[key] += int(v)
    pwt, single, paired = [],[],[]
    for (a,b),v in sig.items():
        pwt.append(v)
        single.append(np.flatnonzero(np.unpackbits(np.frombuffer(a,np.uint8),count=n)))
        paired.append(np.frombuffer(b,np.int32))
    m = len(pwt)
    capacities = np.array(pwt,dtype=float)
    selected = [set() for _ in range(m)]
    # Column generation only proposes allocations. Terminate successfully
    # only after checking all row budgets and all payments with integers.
    den = 1<<42
    for it in range(50):
        es, ep, e2 = [],[],[]
        for j,(s,extra) in enumerate(zip(single,selected)):
            use = sorted(extra)
            es.extend(s)
            e2.extend([-1]*len(s))
            ep.extend([j]*(len(s)+len(use)))
            es.extend(I[use])
            e2.extend(J[use])
        es,ep,e2 = (np.asarray(a,np.int32) for a in (es,ep,e2))
        N = len(es)
        a = np.arange(N)
        two = e2>=0
        row = np.r_[es,e2[two],n+ep,np.arange(n)]
        col = np.r_[a,a[two],a,np.full(n,N)]
        val = np.r_[-capacities[ep]/W[es],-capacities[ep[two]]/W[e2[two]],
                    np.ones(N+n)]
        D = coo_matrix((val,(row,col)),shape=(n+m,N+1)).tocsr()
        cost = np.zeros(N+1)
        cost[-1] = -1
        sol = linprog(cost,A_ub=D,b_ub=np.r_[np.zeros(n),np.ones(m)],
                      bounds=(0,None),method="highs")
        if not sol.success:
            return ("LP not certified",sol.message,n,m)
        alloc = [max(0,round(float(x)*den)) for x in sol.x[:-1]]
        ranges = np.searchsorted(ep,np.arange(m+1))
        paid = [0]*n
        for j in range(m):
            lo,hi = ranges[j:j+2]
            excess = sum(alloc[lo:hi])-den
            if excess>0:
                e = max(range(lo,hi),key=alloc.__getitem__)
                alloc[e]-=excess
            assert min(alloc[lo:hi])>=0 and sum(alloc[lo:hi])<=den
            for e in range(lo,hi):
                if alloc[e]:
                    amt = alloc[e]*pwt[j]
                    paid[es[e]] += amt
                    if e2[e]>=0:
                        paid[e2[e]] += amt
        lower = min(Fraction(x,den*int(v)) for x,v in zip(paid,W))
        if lower>=1:
            return ("certified",str(lower),n,m,it,N,int(W.sum()))
        mu = -sol.ineqlin.marginals[:n]/W
        price = -sol.ineqlin.marginals[n:]
        added = 0
        for j,ps in enumerate(paired):
            if not len(ps):
                continue
            gain = capacities[j]*(mu[I[ps]]+mu[J[ps]])-price[j]
            pos = np.flatnonzero(gain>1e-10)
            if not len(pos):
                continue
            best = pos[np.argsort(gain[pos])[-5:]]
            prev = len(selected[j])
            selected[j].update(map(int,ps[best]))
            added += len(selected[j])-prev
        if not added:
            return ("no certificate",str(lower),n,m,it,N,int(W.sum()))
    return ("iteration limit",str(lower),n,m,it,N,int(W.sum()))

hard = [(28,32),(32,34),(32,36),(34,36),(24,34),(26,32),(26,34),
        (26,36),(28,34),(28,36)]
for c in hard:
    if monotonic()-start>235:
        break
    print("cuts",c,test(c),"elapsed",round(monotonic()-start,2),flush=True)
```
