```python
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb

# Give an explicit field-size cutoff for arbitrary half-density cores,
# not just pencil cores. No assumption on old points lying in P or Q.
p0, rad = F(1,2), F(1,10)  # all actual densities in [2/5,3/5]
degrees = ((10,9,8),(9,9,8),(7,7,7),(4,4,4),(0,0,0))
targets = ((15,), (14,13,11), (10,))
w = [[sum((-1)**((u^v).bit_count()) for u in us if (v&u)==v)
      for v in range(16)] for us in targets]

@cache
def G(q,n,k):
    if not 0 <= k <= n:
        return 0
    if k==0 or k==n:
        return 1
    return G(q,n-1,k-1)+q**k*G(q,n-1,k)

def patterns(d):
    # All flags before either support saturates, for d specified labels.
    def go(s,k,mask,steps,mult):
        if k==d:
            yield mask,steps,mult
        for r in range((mask.bit_length() if mask else 0)+1,5):
            for l in range(k,d+1):
                t = r-l
                if s<=t:
                    yield from go(t,l,mask|(1<<(r-1)),steps+(t,),
                                  mult*comb(d-k,l-k))
    return go(0,0,0,(),1)

def saturated(i,j):
    # The first color saturates at a proper step. All i distinguished
    # labels of that color have occurred strictly before saturation.
    def go(s,k,l,sat,mask,steps,mult):
        if sat and l==j:
            yield mask,steps,mult
        last = mask.bit_length()
        for t in range(s,5):
            for ll in range(l,j+1):
                for kk in range(k,i+1):
                    for z in ((1,) if sat else (0,1)):
                        if z and (t<3 or kk!=i or k!=i):
                            continue
                        r=t+ll+(0 if z else kk)
                        if last<r<=4:
                            yield from go(t,kk,ll,z,mask|(1<<(r-1)),steps+(t,),
                                          mult*comb(i-k,kk-k)*comb(j-l,ll-l))
    return go(0,0,0,0,0,(),1)

@cache
def interval(Q,i,j):
    # Bound [binom(m,i)binom(n,j)](A,B,C), normalized coordinatewise
    # by q^degrees, uniformly for prime powers q>=Q. Use the ordinary
    # binomial basis even in the small-count chambers: only the test
    # whether the old trace plus all labels spans a saturated flat is
    # frozen to the chosen chamber. This test stabilizes at three.
    d=i+j
    D=degrees[d]
    main=[[0,0] for _ in D]
    err=[F(0) for _ in D]
    for mask,steps,mult in patterns(d):
        s,e,v=0,0,mult
        for t in steps:
            e+=(t-s)*(5-t)
            v*=G(Q,5-s,t-s)
            s=t
        bad=F(0)
        for t in set(steps)-{0}:
            # Bigger-than-generic intersection with P or Q: union
            # bound over points in the intersection, or in its dual.
            exp=3-t if t<=2 else t-1
            bad+=2*F(Q,Q-1)**2/Q**exp
            if t>=2:
                # A nonspanning trace occupies <1/q of the points.
                # Pair transitivity gives variance <= N_t/4.
                bad+=1/(4*Q**(t-1)*(p0-rad-F(1,Q))**2)
        point=int(1 in steps)
        for k in range(3):
            weight=w[k][mask]
            if not weight:
                continue
            assert e<=D[k]
            lead=mult if e==D[k] else 0
            main[k][point]+=weight*lead
            norm=F(v,Q**D[k])
            # Gaussian polynomials have nonnegative coefficients:
            # the normalized tail at Q bounds the tail at every q>=Q.
            err[k]+=abs(weight)*(norm-lead+bad*norm)

    for x,y in ((i,j),(j,i)):
        for mask,steps,mult in saturated(x,y):
            s=steps[-1]
            v=mult*G(Q,2,s-3)  # terminal rational subspace contains P
            e=(s-3)*(5-s)
            for a,b in zip(steps,steps[1:]):
                v*=G(Q,b,a)
                e+=a*(b-a)
            for k in range(3):
                if w[k][mask]:
                    assert e<D[k]
                    err[k]+=F(abs(w[k][mask])*v,Q**D[k])
    ans=[]
    for k,(a,b) in enumerate(main):
        mid=a+b*p0
        radius=abs(b)*rad+err[k]
        ans.append((mid-radius,mid+radius))
    return tuple(ans)

def overlap(i,k,I):
    return comb(I,i)*comb(i,i+k-I) if max(i,k)<=I<=i+k else 0

def check(Q):
    bounds={(i,j):interval(Q,i,j) for i,j in product(range(3),repeat=2)}
    if min(lo for entry in bounds.values() for lo,hi in entry)<=0:
        return None
    lower={}
    for I,J in product(range(5),repeat=2):
        terms=[]
        for i,j,k,l in product(range(3),repeat=4):
            mult=overlap(i,k,I)*overlap(j,l,J)
            if mult:
                X,Y=bounds[i,j],bounds[k,l]
                d,e=degrees[i+j],degrees[k+l]
                terms.extend([(d[1]+e[1],mult*X[1][0]*Y[1][0]),
                              (d[0]+e[2],-4*mult*X[0][1]*Y[2][1])])
        E=max(e for e,v in terms)
        # Positive subleading terms may be dropped; negative ones are
        # bounded below by their value at Q after normalizing by q^E.
        lower[I,J]=sum(v for e,v in terms if e==E)+sum(
            v/Q**(E-e) for e,v in terms if e<E and v<0)
    return min((v,idx) for idx,v in lower.items())

for k in range(5,33):
    Q=2**k
    result=check(Q)
    if result and result[0]>0:
        v,idx=result
        print("All 25 normalized D coefficients positive for q >=",Q,
              "and point density in [2/5,3/5].")
        print("Worst certified coefficient index:",idx,
              "lower bound rounded DOWN to millionths:",(10**6*v)//1,"/ 1000000")
        print("Previous dyadic cutoff succeeded:",bool(check(Q//2) and check(Q//2)[0]>0))
        break
else:
    print("No cutoff certified through 2^32.")
```
