```python
from math import comb, factorial
from fractions import Fraction
from functools import cache
from itertools import combinations
from random import Random

# Keep the entire first-row width W symbolic. Set n=lambda_2, p=len(mu).
# The differentiated Pfaffian gives
#   [t]Omega = integral_0^1 s^p (1-s)^(W-p-1) H(s) ds,
# where H has integer coefficients, degree <= n, and is INDEPENDENT of W.
# In the ordered-pair kernel, the normalized moments are
# u_k=(p+1)...(p+k)/((W+1)...(W+k)); their generating function U
# enters as (2-y)U(y)-1. Before integration the row-i kernel is thus
# [y^b](1-y)^(p+1-i) (1-(1-s)y)/(1-s*y), b=lambda_i.
# Nonnegative Bernstein coefficients certify every integer W >= n+1
# simultaneously; a negative Bernstein coefficient alone is NOT a counterexample.

@cache
def brow(n, a, b):
    # Coefficients in the unnormalized degree-n basis s^k(1-s)^(n-k).
    def f(j):
        if j < 0:
            return 0
        if a < 0:
            return comb(j-a-1, j)
        return (-1)**j*comb(a,j) if j <= a else 0
    power = tuple((1 if j == 0 else 2)*f(b-j)-f(b-j-1) for j in range(b+1))
    return tuple(sum(power[j]*comb(n-j,k-j) for j in range(min(b,k)+1))
                 for k in range(n+1))

@cache
def binrow(n):
    return tuple(comb(n,k) for k in range(n+1))

def bern(tail, M):
    e, p, n = len(tail)+1, len(M), tail[0]
    m = e-p
    h = [0]*(e+1)
    for i in range(e,1,-1):
        a = M[i-2] if i <= p+1 else 1
        h[i] = ((-1)**(i-p-2) if i >= p+2 else 0) - sum(
            h[j]*comb(tail[j-2]-a+j-i,j-i) for j in range(i+1,e+1)
            if tail[j-2] >= a)
    v = list(binrow(n)) if m%2 else [0]*(n+1)
    for i in range(2,e+1):
        if h[i]:
            row = brow(n,p+1-i,tail[i-2])
            v = [x+h[i]*y for x,y in zip(v,row)]
    return tuple(v)

def integral(W,p,v):
    n = len(v)-1
    return Fraction(sum(c*factorial(p+k)*factorial(W-p-1+n-k)
                        for k,c in enumerate(v)), factorial(W+n))

def strict_cert(L,M):
    # Enumerate just the intermediate shifted ideals, from the definitions.
    P = []
    def visit(a):
        j = len(a)
        if j >= len(M):
            P.append(a)
        if j == len(L):
            return
        lo = M[j] if j < len(M) else 1
        hi = min(L[j],a[-1]-1) if j else L[0]
        for x in range(lo,hi+1):
            visit(a+(x,))
    visit(())
    ids = {x:i for i,x in enumerate(P)}
    E = []
    for k,x in enumerate(P):
        for j,b in enumerate(x):
            if j+1<len(x) and x[j+1]==b-1:
                continue
            y = x[:j]+((b-1,) if b>1 else ())+x[j+1:]
            if y in ids:
                E.append((j,j+b,ids[y],k))
    E.sort()
    old = [0]*len(P)
    old[ids[M]] = 1
    cs = []
    for _ in range(sum(L)-sum(M)):
        new = old.copy()
        for _,__,a,b in E:
            new[b] += new[a]
        old = [a-b for a,b in zip(new,old)]
        cs.append(old[ids[L]])
    return tuple(cs), sum(Fraction((-1)**(j-1)*v,j) for j,v in enumerate(cs,1))

for L,M,ref in [
    ((9,8,7,6,5,4,3,2,1),(),Fraction(128,109395)),
    ((10,9,8,7,6,5,4,3,1),(3,1),Fraction(1423,2558160)),
    ((13,12,11,10,9,8,7,6,5,4,3,1),(3,1),Fraction(540887,8923714800)),
    ((14,13,12,11,10,9,8,7,6,5,4,3,1),(3,1),Fraction(71011,2433740400))]:
    v = bern(L[1:],M)
    assert integral(L[0],len(M),v) == ref, (L,M,v)
    print("known minimum:",L[0],M,ref,"Bernstein vector",v,flush=True)

for tail,M in [((6,4,3,1),(5,2)),((7,6,4,1),(6,3)),
               ((7,5,4,2,1),(5,3)),((6,5,3,1),(4,2))]:
    v = bern(tail,M)
    for W in (tail[0]+1,tail[0]+4):
        L = (W,)+tail
        assert integral(W,len(M),v)==strict_cert(L,M)[1], (L,M,v)
print("8 independent strict-chain checks across first-row extensions.",flush=True)

def inners(tail,p,a=()):
    j = len(a)
    if j == p:
        if any(x-y>1 for x,y in zip(a,a[1:])):
            yield a
        return
    hi = min(tail[j],a[-1]-1) if a else tail[0]
    for b in range(p-j,hi+1):
        yield from inners(tail,p,a+(b,))

def exhaustive(n):
    for k in range(2,n):
        for low in combinations(range(n-1,0,-1),k):
            tail = (n,)+low
            for p in range(2,len(tail)):
                for M in inners(tail,p):
                    yield tail,M

def sampled(n,nt):
    rng = Random(260710+n)
    seen = set()
    for _ in range(nt):
        e = rng.randint(4,min(n+1,22))
        tail = (n,)+tuple(sorted(rng.sample(range(1,n),e-2),reverse=True))
        p = rng.randint(2,e-2)
        a = []
        for j in range(p):
            hi = min(tail[j],a[-1]-1) if a else tail[0]
            a.append(rng.randint(p-j,hi))
        M = tuple(a)
        if any(x-y>1 for x,y in zip(M,M[1:])) and (tail,M) not in seen:
            seen.add((tail,M))
            yield tail,M

for n in (6,7,8,9,10,12,16,24,32,48):
    count = mixed = badfirst = 0
    minv = None
    worst = None
    negative = None
    for tail,M in (exhaustive(n) if n<=9 else sampled(n,800)):
        v = bern(tail,M)
        count += 1
        first = next((c for c in v if c),0)
        if minv is None or min(v)<minv:
            minv = min(v)
            worst = tail,M,v
        if min(v)<0 or not first:
            mixed += 1
            badfirst += first<=0
            for W in (n+1,n+2,2*n,4*n,16*n,256*n):
                val = integral(W,len(M),v)
                if val<0:
                    negative = ((W,)+tail,M,val,v)
                    break
            if negative:
                break
    print("lambda_2",n,"tested",count,"certified positive for ALL first-row widths",count-mixed,
          "inconclusive Bernstein vectors",mixed,"nonpositive first nonzero",badfirst,
          "minimum Bernstein entry",minv,flush=True)
    if mixed:
        print("mixed example",worst,flush=True)
    if negative:
        print("NEGATIVE CANDIDATE",negative,flush=True)
        L,M,val,_ = negative
        if L[0]<=18:
            cs,ref = strict_cert(L,M)
            assert ref==val
            print("CERTIFIED",L,M,ref,"strict chain counts",cs,flush=True)
        break
```
