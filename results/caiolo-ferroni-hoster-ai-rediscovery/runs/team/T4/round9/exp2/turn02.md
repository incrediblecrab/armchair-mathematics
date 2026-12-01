```python
from functools import cache
from fractions import Fraction
from math import comb, factorial
from sympy import QQ
from sympy.polys.rings import ring

R, u, v = ring("u,v", QQ)
one, zero = R.one, R.zero
p, q = u+2, v+2

@cache
def gaussian(n, j, z):
    if j == 0 or j == n:
        return one
    return gaussian(n-1,j-1,z) + z**j * gaussian(n-1,j,z)

@cache
def flats(n, j, z):
    return one if j == 0 else z**(n-j)*gaussian(n-1,j-1,z)

@cache
def spanning(j,s):
    if j == 0:
        return one if s == 0 else zero
    if s < j:
        return zero
    c = q**(j-1)
    allsets = one
    for i in range(s):
        allsets = allsets*(c-i)
    allsets = allsets*QQ(1,factorial(s))
    return allsets-sum((flats(j,k,q)*spanning(k,s) for k in range(j)),zero)

def gamma_down(a,b):
    # Propositions 4.6-4.7, independently of the flag-h computation.
    r,d = a+b,(a+b-1)//2
    unit = (one,)+(zero,)*d
    def accumulate(rows, terminal=False):
        ans = [zero]*(d+1)
        for gap, multiplicity, f in rows:
            if not multiplicity:
                continue
            weight = multiplicity if gap%2 else -multiplicity
            for n in range(d+1):
                # For H rather than F, the top x^gap term cancels (Prop. 4.7).
                coeff = sum(f[max(0,n-gap+int(terminal)):n+1],zero)
                if coeff:
                    ans[n] = ans[n]+weight*coeff
        return tuple(ans)

    @cache
    def proper(i,s):
        if i+s == 0:
            return unit
        return accumulate(
            (i+s-h-l, flats(i,h,p)*comb(s,l), proper(h,l))
            for h in range(i+1) for l in range(s+1) if h+l < i+s
        )

    @cache
    def full(k):
        rows = [(k-j,flats(k,j,q),full(j)) for j in range(k)]
        for i in range(a):
            for s in range(a-i+k):
                m = sum((flats(k,j,q)*spanning(j,s)
                         for j in range(max(0,s-a+i+1),min(k,s)+1)),zero)
                if m:
                    rows.append((a+k-i-s,flats(a,i,p)*m,proper(i,s)))
        return accumulate(rows,k==b)

    h = full(b)
    g = []
    for j in range(d+1):
        g.append(h[j]-sum((g[i]*comb(r-1-2*i,j-i) for i in range(j)),zero))
    return g

baseline = {
    (3,3):(15,586,1270),
    (3,4):(364,27219,127090,37387),
    (4,3):(105,6813,30820,9039),
    (4,5):(298216,82306823,1327426748,2909928508,522460624),
    (5,4):(38341,8102022,117867019,242103386,41410982)
}

def evaluate(gs,point):
    n,m = point.numerator,point.denominator
    d = len(gs)-1
    return sum((g*((-n)**i*m**(d-i)) for i,g in enumerate(gs)),zero)

def stats(f):
    return (len(f),str(min(f.values())),str(f.get((0,0),0)))

points = sorted({Fraction(i,16)*Fraction(2)**k for i in range(16,32) for k in range(-16,17)}
                | {Fraction(i,j) for i in range(1,21) for j in range(1,21)})
for ab, expected in baseline.items():
    gs = gamma_down(*ab)
    assert tuple(g.get((0,0),0) for g in gs)==expected
    d = len(gs)-1
    print(ab, "gamma coefficient stats (terms,min,constant)",[stats(g) for g in gs],flush=True)
    # Each coefficient of a cut evaluation is a univariate polynomial in
    # the cut, cleared of denominators for fast exact sign tests.
    keys = sorted(set.union(*(set(g) for g in gs)))
    rows = []
    for key in keys:
        line = [Fraction(g.get(key,0)) for g in gs]
        from math import lcm
        den = lcm(*(c.denominator for c in line))
        rows.append([int(c*den) for c in line])
    assert keys[0]==(0,0)
    legal = [[] for _ in range(d+1)]
    close = [None]*(d+1)
    old,idx = 1,0
    for x in points:
        n,m=x.numerator,x.denominator
        weights=[(-n)**i*m**(d-i) for i in range(d+1)]
        vals=[sum(i*j for i,j in zip(line,weights)) for line in rows]
        sign=(vals[0]>0)-(vals[0]<0)
        if not sign:
            continue
        if sign!=old:
            old,idx=sign,idx+1
        misses=sum(z*sign<0 for z in vals)
        if not misses:
            legal[idx].append(x)
        score=(misses,n+m,m,x)
        if close[idx] is None or score<close[idx]:
            close[idx]=score
    assert idx==d
    for j in range(1,d):
        if not legal[j]:
            print("  no coefficientwise cut in interval",j,"best",close[j],flush=True)
        else:
            x=min(legal[j],key=lambda z:(z.numerator+z.denominator,z.denominator))
            f=evaluate(gs,x)*((-1)**j)
            print("  cut",-x,"signed denominator-cleared stats",stats(f),
                  "sample pass range",str(legal[j][0]),str(legal[j][-1]),flush=True)
    if ab==(3,3):
        print("  independent symbolic discriminant",stats(gs[1]**2-4*gs[0]*gs[2]),flush=True)
```
