```python
from math import comb, lcm
from fractions import Fraction
from functools import cache
from itertools import accumulate
from random import Random

# Check a proposed cancellation-free bound for the SAME Pfaffian derivative.
# Write q=1-s, W=lambda_1, p=len(mu), b=lambda_{p+2}. The proposed
# integrand is H=1+(2s-1)(A-B), against s^p q^(W-p-1) ds, where:
#   A = sum_{x=1}^b g(x) s^(x-1);
#   B = sum_d h[d] s^(b[d]-1-d) q^d.
# Each monomial in B corresponds to a stopping prefix after a seed x in A.
# If these are prefix-free for each x, then 0 <= A-B <= A.
# Since g(x)<=2^(x-1), H >= (2s)^b on [0,1/2] and H >= 1 on [1/2,1].
# All computations below are exact.

def profile(L,M):
    e,p = len(L),len(M)
    assert e-p>=2
    g = [0]*(L[1]+1)
    fixed = []
    for i in range(e,1,-1):
        a = M[i-2] if i<=p+1 else 1
        b = L[i-1]
        # g_i(k) = 1_{i>=p+2} + sum_{a<=u<k} g_{i+1}(u) on [a,b].
        nxt = [0]*len(g)
        c = int(i>=p+2)
        for k in range(a,b+1):
            nxt[k] = c
            c += g[k]
        g = nxt
        if i==p+2:
            seed = tuple(g[1:b+1])
        if i<=p+1:
            fixed.append((a,b,g[b]))
    return seed,tuple(fixed)

@cache
def beta(i,j):
    return Fraction(1, i*comb(i+j-1,i))

@cache
def signed_beta(W,p,k,d):
    # Integral of (2s-1)*s^k*(1-s)^d against the beta weight.
    i,j = p+k+1,W-p+d
    return beta(i,j)*Fraction(i-j,i+j)

def integral(L,M,seed,fixed):
    W,p = L[0],len(M)
    return (beta(p+1,W-p)
            +sum(g*signed_beta(W,p,x-1,0) for x,g in enumerate(seed,1))
            -sum(h*signed_beta(W,p,b-1-d,d) for d,(a,b,h) in enumerate(fixed)))

def literal_prefix_check(L,M):
    seed, fixed = profile(L,M)
    assert all(0<=g<=2**k for k,g in enumerate(seed))
    n = L[1]
    observed = [0]*len(fixed)
    for x,g in enumerate(seed,1):
        # Record d failures at positions y_1,...,y_d in (x,b_d],
        # with y_0=x. Lower thresholds come from mu; upper thresholds
        # require y_j <= b_{j-1}. Distinct stopping cylinders must be disjoint.
        def enumerate_prefix(d,last):
            a,b,h = fixed[d]
            if last<a:
                return
            observed[d] += g
            if d+1<len(fixed):
                for nxt in range(last+1,b+1):
                    enumerate_prefix(d+1,nxt)
        if fixed:
            enumerate_prefix(0,x)
        for word in range(1<<(n-x)):
            stops = []
            fails = [x]+[x+1+j for j in range(n-x) if word>>j&1]
            for d,(a,b,h) in enumerate(fixed):
                if (len(fails)>d
                    and (len(fails)==d+1 or fails[d+1]>b)
                    and all(fails[j]>=fixed[j][0] and
                            (not j or fails[j]<=fixed[j-1][1]) for j in range(d+1))):
                    stops.append(d)
            assert len(stops)<=1,(L,M,x,word,stops)
    assert observed==[h for _,_,h in fixed],(L,M,observed,fixed)

def parts(w):
    return [tuple(i for i in range(w,0,-1) if m&(1<<(i-1))) for m in range(1<<w)]

def inside(a,b):
    return len(a)<=len(b) and all(x<=y for x,y in zip(a,b))

def lattice(P):
    ids = {x:i for i,x in enumerate(P)}
    E = []
    for i,x in enumerate(P):
        for j,b in enumerate(x):
            if j+1<len(x) and x[j+1]==b-1:
                continue
            y = x[:j]+((b-1,) if b>1 else ())+x[j+1:]
            if y in ids:
                E.append((j,j+b,ids[y],i))
    return [(u,v) for _,__,u,v in sorted(E)]

w = 10
P = parts(w)
E = lattice(P)
D = lcm(*range(1,w*(w+1)//2+1))
checks = 0
minval = None
rng = Random(710)
probes = []
for m,M in enumerate(P):
    dest = [(i,L) for i,L in enumerate(P)
            if len(L)>=len(M)+2 and all(u<=b for u,b in zip(M,L[1:]))]
    if not dest:
        continue
    old = [0]*len(P)
    old[m] = 1
    log = [0]*len(P)
    for j in range(1,w*(w+1)//2-sum(M)+1):
        new = old.copy()
        for u,v in E:
            new[v] += new[u]
        old = [x-y for x,y in zip(new,old)]
        c = (-1)**(j-1)*(D//j)
        for i,k in enumerate(old):
            if k:
                log[i] += c*k
    for i,L in dest:
        seed, fixed = profile(L,M)
        actual = integral(L,M,seed,fixed)
        assert actual==Fraction(log[i],D),(L,M,actual,Fraction(log[i],D))
        assert actual>=Fraction(1,2**L[0]*(L[0]-len(M))),(L,M,actual)
        checks += 1
        if minval is None or actual<minval[0]:
            minval = actual,L,M
        if len(probes)<64:
            probes.append((L,M))
        else:
            j = rng.randrange(checks)
            if j<64:
                probes[j] = L,M
print("Independent strict-chain vs beta-integral checks:",checks,
      "width <= 10; minimum",minval,flush=True)
for L,M in probes:
    literal_prefix_check(L,M)
print("Literal binary-word prefix-disjointness and exact multiplicities: 64 intervals agree.",
      flush=True)

for L,M in [((14,13,12,11,10,9,8,7,6,5,4,3,1),(3,1)),
            ((20,17,14,12,9,7,5,4,1),(16,11,7,6,2)),
            ((48,33,27,24,17,15,12,8,5,2),(30,24,11,7,4))]:
    seed,fixed = profile(L,M)
    val = integral(L,M,seed,fixed)
    print("Explicit integral data",L,M,"seed",seed,"(a_d,b_d,h_d)",fixed,
          "[t]Omega",val,"bound",Fraction(1,2**L[0]*(L[0]-len(M))),flush=True)
```
