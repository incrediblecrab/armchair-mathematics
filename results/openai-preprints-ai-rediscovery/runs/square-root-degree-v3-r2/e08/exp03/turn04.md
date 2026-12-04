```python
from collections import defaultdict
from functools import lru_cache
from fractions import Fraction
from math import gcd
from time import monotonic

# Drop the bound on the number of minterms. Splitting on coordinate i
# gives two minterm families: remove the terms containing i, or shorten
# those terms by i. If q,r are their diagonals, t=q+p(r-q).
# Crucial compatibility across *all* splits of a single family:
#                   t' = sum_i (r_i-q_i).
# Each relevant coordinate contributes a nonzero, nonnegative polynomial.
def close(D, seconds, paircap):
    start = monotonic()
    grid = [(1,2),(0,1),(1,1),(1,4),(3,4),(1,8),(7,8)][:D]
    weights = [tuple(a**i * b**(D-1-i) for i in range(D)) for a,b in grid]
    def vals(poly):
        return tuple(sum(a*b for a,b in zip(w,poly)) for w in weights)
    @lru_cache(None)
    def deriv(t):
        return vals(tuple(i*t[i] for i in range(1,D+1)))
    # Returns False only on an exact exclusion. On an expensive local
    # integer-cone membership test, safely keep the candidate.
    def possible(t, vs):
        y = deriv(t)
        if min(y)<0: return False
        vs = sorted(set(v for v in vs if all(a<=b for a,b in zip(v,y))),reverse=True)
        if not vs: return False
        if y in vs: return True
        if len(vs)==1:
            v=vs[0]
            m,rem=divmod(y[0],v[0])
            return not rem and all(m*a==b for a,b in zip(v,y))
        # Dual tests relative to the midpoint, all with integer arithmetic.
        for j in range(1,len(y)):
            ds=[v[0]*y[j]-v[j]*y[0] for v in vs]
            if min(ds)>0 or max(ds)<0: return False
            if min(ds)==0 or max(ds)==0:
                vs=[v for v,a in zip(vs,ds) if a==0]
        if any(y[j] % (gcd(*(v[j] for v in vs)) or (abs(y[j])+1))
               for j in range(len(y))): return False
        calls=0
        @lru_cache(None)
        def solve(j,y):
            nonlocal calls
            calls+=1
            if calls>1200: return True
            if not any(y): return True
            if j==len(vs) or not y[0]: return False
            v=vs[j]
            n=min(b//a for a,b in zip(v,y) if a)
            if j+1==len(vs): return all(n*a==b for a,b in zip(v,y))
            return any(solve(j+1,tuple(b-k*a for a,b in zip(v,y)))
                       for k in range(n,-1,-1))
        return solve(0,y)
    z=(0,)*(D+1)
    A={z,(1,)+z[1:]}
    def lifted(t):
        den=2**D
        m=sum(c << (D-i) for i,c in enumerate(t))
        s=sum(2*i*c << (D-i) for i,c in enumerate(t))
        return Fraction(s+abs(2*m-den),den)
    for it in range(1,100):
        groups=defaultdict(list)
        for q in A: groups[q[-1]].append(q)
        pairs=sum(len(v)**2 for v in groups.values())
        if pairs>paircap or monotonic()-start>seconds:
            print("LIMIT before round",it,"D",D,"profiles",len(A),"pairs",pairs,flush=True)
            return
        cand=defaultdict(list)
        for G in groups.values():
            pv=[vals(q[:-1]) for q in G] # top coefficients cancel in differences
            for q,vq in zip(G,pv):
                for r,vr in zip(G,pv):
                    if vq[0]>=vr[0] or any(a>b for a,b in zip(vq,vr)): continue
                    t=(q[0],)+tuple(q[i]+r[i-1]-q[i-1] for i in range(1,D+1))
                    if t not in A:
                        cand[t].append(tuple(b-a for a,b in zip(vq,vr)))
        new={t for t,vs in cand.items() if possible(t,vs)}
        print("D",D,"round",it,"prior",len(A),"candidates",len(cand),
              "added",len(new),"max",max(map(lifted,A|new)),flush=True)
        if not new:
            M=max(map(lifted,A))
            print("FIXED, arbitrary minterm count. D",D,"upper bound",M,
                  "maximizers",sorted(t for t in A if lifted(t)==M)[:8],flush=True)
            return
        A.update(new)
for d,sec,cap in [(1,5,10000),(3,10,200000),(5,65,2000000),(7,115,2200000)]:
    close(d,sec,cap)
```
