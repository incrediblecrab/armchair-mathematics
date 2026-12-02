```python
from math import comb, lcm, floor, ceil
from fractions import Fraction as Q
from functools import cache
import sympy as sp

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def stretch(p,gap,scalar):
    out = [0]*(len(p)+gap)
    for i,v in enumerate(p):
        for j in range(gap+1):
            out[i+j] += scalar*v
    return out

def add(p,q,c=1):
    return tuple(a+c*b for a,b in zip(p,q,strict=True))

def gamma(h):
    h = list(h)
    d = len(h)-1
    g = []
    for i in range(d//2+1):
        g.append(h[i])
        for j in range(d-2*i+1):
            h[i+j] -= g[-1]*C(d-2*i,j)
    assert not any(h)
    return tuple(g)

# Use the complementary description. A block of N becomes a circuit
# of M of size d<=r. Distinct such circuits have union of size >=r+2.
# For one d-circuit the matroid is trunc_r(U_{d-1,d} + Boolean_{n-d}).
# A=K^{-1}; H*=AB. At the top H* is the sum over proper flats F of
# A_{0F} (B_{FE}-K_{FE}). The following computes A on lower intervals.
@cache
def boolean(j):
    if not j:
        return (1,)
    p = (0,)*(j+1)
    for i in range(j):
        gap = j-i
        p = add(p,stretch(boolean(i),gap,(-1)**(gap+1)*C(j,i)))
    return p

@cache
def product(d,b):
    rank = d-1+b
    p = (0,)*(rank+1)
    for i in range(d-1):
        for j in range(b+1):
            gap = rank-i-j
            p = add(p,stretch(boolean(i+j),gap,(-1)**(gap+1)*C(d,i)*C(b,j)))
    for j in range(b):
        gap = b-j
        p = add(p,stretch(product(d,j),gap,(-1)**(gap+1)*C(b,j)))
    return p

def contribution(r,p):
    gap = r+1-len(p)
    return gamma(stretch(p,gap-1,(-1)**(gap+1)))

@cache
def profiles(r):
    U = [contribution(r,boolean(j)) for j in range(r)]
    diff = {}
    for d in range(2,r+1):
        A = []
        for b in range(r-d+1):
            v = add(contribution(r,product(d,b)),U[d-1+b],-d)
            if d+b<r:
                v = add(v,U[d+b],-1)
            A.append(v)
        diff[d] = A
    return U,diff

def at(V,n):
    return tuple(sum(C(n,b)*v[i] for b,v in enumerate(V)) for i in range(len(V[0])))

def actual(r,n):
    U,V = profiles(r)
    return [at(U,n)]+[at(V[d],n-d) for d in range(2,r+1)]

g = actual(7,10)
assert add(add(add(g[0],g[5-1]),g[6-1]),g[7-1]) == (69,5618,27906,8678)

def build(r):
    # At most binom(n,m)/binom(d,m) d-circuits: an m-set lies in at
    # most one, for m=max(0,2d-r-1), including m=0 (at most one circuit).
    ms = [max(0,2*d-r-1) for d in range(2,r+1)]
    den = lcm(*(C(d,m) for d,m in zip(range(2,r+1),ms)))
    def samples(n):
        weights = [den]+[den//C(d,m)*C(n,m) for d,m in zip(range(2,r+1),ms)]
        return [tuple(w*z for z in v) for w,v in zip(weights,actual(r,n))]
    n0 = r+3
    vals = [samples(n) for n in range(n0,n0+r+1)]
    newton = []
    while vals:
        newton.append(vals[0])
        vals = [[add(v,u,-1) for v,u in zip(B,A)] for A,B in zip(vals,vals[1:])]
    assert all(not any(v) for v in newton.pop())
    @cache
    def column(N,b):
        return [tuple(sum(C(N-n0,i-b)*newton[i][d][j] for i in range(b,r))
                      for j in range((r+1)//2)) for d in range(r)]
    return n0,den,column

def testval(v,j,t):
    a,b = t
    m = len(v)-1
    return sum((-1)**(i+j)*z*a**i*b**(m-i) for i,z in enumerate(v))

def budget(V,j,t):
    return testval(V[0],j,t)+sum(min(0,testval(v,j,t)) for v in V[1:])

z = sp.symbols("z")
def boxes(v):
    p = sp.Poly.from_list([(-1)**i*a for i,a in reversed(list(enumerate(v)))],z)
    b = p.intervals(eps=sp.Rational(1,10**9))
    return [(Q(str(l)),Q(str(u))) for (l,u),mult in b if l>0 and mult==1]

for r in (7,9,11):
    n0,den,column = build(r)
    top = column(n0,r-1)
    assert all(not any(v) for v in top[1:-1])
    B = [boxes(top[0]),boxes(add(top[0],top[-1]))]
    m = (r-1)//2
    print("r",r,"asymptotic endpoint positive simple root counts",list(map(len,B)),flush=True)
    if min(map(len,B))!=m:
        print("asymptotic endpoint coefficients",top[0],add(top[0],top[-1]))
        continue
    chosen = []
    for j in range(m+1):
        if j==0 or j==m:
            ts = [(0,1)] if j==0 else [(1,0)]
        else:
            lo,hi = max(b[j-1][1] for b in B),min(b[j][0] for b in B)
            if lo>=hi:
                print("j",j,"no asymptotic common separator",flush=True)
                break
            qs = set()
            for b in range(1,121):
                a0,a1 = floor(b*lo)+1,ceil(b*hi)-1
                if a0<=a1:
                    qs.update(Q(a,b) for a in (a0,(a0+a1)//2,a1))
            for i in range(1,51):
                q = ((lo*i+hi*(51-i))/51).limit_denominator(10000)
                if lo<q<hi:
                    qs.add(q)
            ts = [(q.numerator,q.denominator) for q in sorted(qs,key=lambda q:(q.denominator,q.numerator))]
        best = None
        for t in ts:
            @cache
            def ok(N):
                return all(budget(column(N,b),j,t)>=(b==0) for b in range(r))
            # All Newton coefficients simultaneously bounded for every choice
            # of which individual per-size packing losses attain their caps.
            # Taylor shifting in the binomial basis preserves these signs.
            if best is not None and (best[0]==n0 or not ok(best[0]-1)):
                continue
            hi = n0
            while not ok(hi) and hi<=100000:
                hi = n0+2*(hi-n0)+1
            if hi>100000:
                continue
            lo = n0-1
            while hi-lo>1:
                mid=(lo+hi)//2
                if ok(mid):
                    hi=mid
                else:
                    lo=mid
            if best is None or hi<best[0]:
                best=(hi,t)
        if best is None:
            print("j",j,"unresolved",flush=True)
            break
        chosen.append(best)
    if len(chosen)==m+1:
        N = max(u for u,t in chosen)
        mins = [min(budget(column(N,b),j,t) for b in range(r))
                for j,(u,t) in enumerate(chosen)]
        print("all n >=",N,"individual thresholds and separators",chosen,
              "scale",den,"min over all shifted Newton coefficients",mins,flush=True)
```
