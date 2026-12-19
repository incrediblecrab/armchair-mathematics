```python
from math import comb
from fractions import Fraction
from functools import lru_cache

P = 2470802868028531
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

@lru_cache(None)
def cut_counts(n,k,s,h):
    return tuple(C(k,j)*C(n-k,s-j) if j>=h else 0 for j in range(k+1))

@lru_cache(None)
def nested(n,k,s,t,h):
    # Uniform s- and t-subsets, each conditioned to have >=h in [k].
    # Verify a coupling by quantiles: J_s <= J_t <= J_s+(t-s).
    # Then on each side of k, use nested prefixes of a random permutation.
    assert 0<=s<=t<=n
    a,b = cut_counts(n,k,s,h),cut_counts(n,k,t,h)
    A,B = sum(a),sum(b)
    if not A:
        return
    assert B
    ca=cb=0
    prefix=[0]
    for v in a:
        prefix.append(prefix[-1]+v)
    for j in range(k+1):
        ca+=a[j]
        cb+=b[j]
        assert cb*A <= ca*B
        assert cb*A >= prefix[max(0,j+1-(t-s))]*B

def volume(side,k,h,a,b):
    if side==0:
        return sum(cut_counts(30,k,a,h))*C(32,b)
    return C(30,a)*sum(cut_counts(32,k,b,h))

def bound(r,d,side,k):
    x = max(21,r-10)-d
    y = r-x
    if not (0<=x<=30 and 0<=y<=32):
        return
    a,b = 30-x,y
    h=(k+2*d+1)//2
    if volume(side,k,h,a,b)==0:
        return
    # In a cone, an outsider at h_30=x+z has both arm prefix defect
    # counts >= the generator's counts minus z. Thus it meets the
    # witness-arm cut h-z. Its exact number is gamma[z]*M[z].
    M=[volume(side,k,h-z,a-z,b-z) for z in range(d) if a>=z and b>=z]
    assert all(M)
    rows=[]
    for xp in range(21,31):
        for yp in range(11):
            t=max(42-x-xp,y+yp-20)
            if t<=0:
                continue
            # A product deletion has BOTH complement-defect arms above
            # the generator's paths minus (t-1). If z<t this includes
            # the same increasing event as for the z-th outsider layer.
            coeff=[]
            for z in range(len(M)):
                if z>=t:
                    coeff.append(0)
                    continue
                small=(a-z,b-z)
                big=(xp,32-yp)
                assert all(i<=j for i,j in zip(small,big))
                nested((30,32)[side],k,small[side],big[side],h-z)
                coeff.append(volume(side,k,h-z,*big))
            rows.append(coeff)
    # Loss >= sum_j max_z coeff[j,z]*gamma[z]. Maximize gain/loss
    # exactly over all nonnegative gamma, ignoring additional constraints.
    if len(M)==1:
        return Fraction(M[0],sum(v[0] for v in rows))
    rays = {(1,0),(0,1)}
    rays.update((b0,a0) for a0,b0 in rows if a0 and b0)
    return max(Fraction(M[0]*i+M[1]*j,
                        sum(max(l*i,v*j) for l,v in rows)) for i,j in rays)

top={}
configs=0
for r in range(63):
    for d in (1,2):
        for side,n in enumerate((30,32)):
            for k in range(1,n+1):
                q=bound(r,d,side,k)
                if q is None:
                    continue
                configs+=1
                for band in (["all","29..33"] if 29<=r<=33 else ["all"]):
                    key=band,d
                    if key not in top or q>top[key][0]:
                        top[key]=q,(r,d,side,k)
print("certified witness configurations",configs,
      "distinct conditional rank-pair couplings checked",nested.cache_info().currsize)
for key,(q,case) in sorted(top.items()):
    print(key,"gain/loss <=",q,"worst configuration (rank,miss,arm,cut length)",case,
          "any selection of at most",q.denominator//q.numerator,
          "such cones has nonpositive net")
```

