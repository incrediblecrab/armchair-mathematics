```python
from itertools import combinations_with_replacement, accumulate
from math import comb
from bisect import bisect_left
from functools import cache, reduce
import sympy as sp

# Index j denotes either all hole sets of rank <= r (2r=2k+j),
# or those of rank < r plus the r-sets containing bit 1 (2r-1=2k+j).
def endpoints(k, side):
    m = 4*k-1+side
    J = range(-4+2*side, 3)
    L = list(accumulate(comb(m,i) for i in range(m+1)))
    def size(j):
        r = k+(j+1)//2
        if j%2 == 0:
            return L[r]
        return (L[r-1] if r else 0)+comb(m-1,r-1)
    @cache
    def shadow(m,r,x,d):
        if not x or not d:
            return x
        if x == comb(m,r):
            return comb(m,r+d)
        split = comb(m-1,r-1)
        if x <= split:
            return shadow(m-1,r-1,x,d)
        return comb(m-1,r+d-1)+shadow(m-1,r,x-split,d)
    @cache
    def H(j,d):
        x = size(j)
        if d < 0 or not x:
            return 0
        r = bisect_left(L,x)
        if r+d>m:
            return 1<<m
        return (L[r+d-1] if r+d else 0)+shadow(
            m,r,x-(L[r-1] if r else 0),d)
    @cache
    def ok(i,j,c):
        # Independent check: maximal hole union, conditioning on bit 1.
        t = 2*k
        good = H(i,t-c-1)+size(j) <= 1<<m
        u = [k+i//2,k+(i-1)//2]
        v = [k+j//2,k+(j-1)//2]
        direct = all(min(m-1,u[e]+v[f])+max(e,f)<=m-t+c
                     for e in range(2) for f in range(2)
                     if u[e]>=0 and v[f]>=0)
        assert direct == good
        return good
    feasible = [z for z in combinations_with_replacement(J,4)
                if all(ok(z[i],z[j],(i&j).bit_count())
                       for i in range(4) for j in range(4))]
    front = [z for z in feasible if not any(
        z!=w and all(a<=b for a,b in zip(z,w)) for w in feasible)]
    return len(feasible),front

A = endpoints(3,0)[1]
B = endpoints(3,1)[1]
for v in (2,3,4,8):
    counts = [endpoints(v,s) for s in range(2)]
    print("k",v,"feasible and maximal endpoint counts",
          [(n,len(f)) for n,f in counts],"same frontiers",
          counts[0][1]==A,counts[1][1]==B)
print("A frontier",A)
print("B frontier",B)

# D=sum_{r<=k} C(4k,r), C=C(4k,k). An endpoint on A has size
# D/2+C*alpha[j]; one on B has size D+C*beta[j].
h = sp.symbols("h")
k = h+2
P = lambda x: sp.Poly(x,h,domain=sp.QQ)
def normalized(side):
    m = 4*k-1+side
    base = sp.Rational(3,4) if not side else sp.Integer(1)
    @cache
    def mass(d):
        if not d:
            return base
        if d>0:
            return sp.cancel(mass(d-1)*(m-k-d+1)/(k+d))
        return sp.cancel(mass(d+1)*(k+d+1)/(m-k-d))
    def increment(j):
        d = (j+1)//2
        r = k+d
        return sp.cancel(mass(d)*(r if j%2 else m-r)/m)
    x = {-2: -sp.Rational(3,8) if not side else -sp.Integer(1)}
    for j in range(-1,3):
        x[j] = sp.cancel(x[j-1]+increment(j))
    for j in (-3,-4):
        x[j] = sp.cancel(x[j+1]-increment(j+1))
    den = reduce(sp.lcm,(sp.denom(y) for y in x.values()))
    den = P(den)
    assert all(c>=0 for c in den.all_coeffs()) and den.eval(0)>0
    return {j:P(sp.cancel(y*den.as_expr())) for j,y in x.items()},den

alpha,da = normalized(0)
beta,db = normalized(1)
polys = []
for u in A:
    for v in B:
        a = [alpha[j] for j in u]
        b = [beta[v[i]] for i in (3,1,2,0)]
        slope = 2*sum(a)*db+sum(b)*da
        offset = 2*sum(x*y for x,y in zip(a,b))
        polys.append((u,v,slope,offset))
print("identities in D/C",[(u,v) for u,v,s,o in polys if s.is_zero and o.is_zero])

# D/C lies between a truncated binomial tail and that same tail plus
# the first omitted ratio bounded by a geometric series.
def cert(lo,hi):
    def nd(x):
        a,b = map(P,sp.fraction(sp.cancel(x)))
        if b.eval(0)<0:
            a,b=-a,-b
        assert b.eval(0)>0 and min(b.all_coeffs())>=0
        return a,b
    bounds = list(map(nd,(lo,hi)))
    fail=[]
    for u,v,s,o in polys:
        if any(max((s*n+o*d).all_coeffs())>0 for n,d in bounds):
            fail.append((u,v))
    print("ratio interval",sp.factor(lo),sp.factor(hi),
          "uncertified",len(fail),"examples",fail[:4],flush=True)
    return not fail

if not cert(sp.Integer(1),sp.Rational(3,2)):
    term = sp.Integer(1)
    total = term
    for j in range(3):
        ratio = (k-j)/(3*k+j+1)
        if cert(total,sp.cancel(total+term*ratio/(1-ratio))):
            break
        term = sp.cancel(term*ratio)
        total = sp.cancel(total+term)
```
