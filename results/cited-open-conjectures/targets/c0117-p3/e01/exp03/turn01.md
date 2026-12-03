```python
from functools import cache
from math import factorial, prod, comb
from collections import Counter
import sympy as sp

def partitions(a, cap):
    if a == 0:
        yield ()
    for k in range(min(a, cap), 0, -1):
        for tail in partitions(a-k, k):
            yield (k,) + tail

@cache
def lower_shapes(a):
    result = []
    for mu in partitions(a, a):
        h = tuple(sum(v > j for v in mu) for j in range(max(mu, default=0)))
        H = prod(v-j+h[j]-i-1 for i, v in enumerate(mu) for j in range(v))
        result.append((h, H))
    return result

@cache
def E(t, a):
    k = t-a
    if k < 1:
        return 0
    total = 0
    for h, H in lower_shapes(a):
        if len(h) <= k:
            hooks = H * factorial(k-len(h)) * prod(k-j+b for j, b in enumerate(h))
            f, rem = divmod(factorial(t), hooks)
            assert rem == 0
            total += f*f
    return total

def products(m, n, r):
    left = sum(E(m-1,a)*E(n+1,r-a) for a in range(r+1))
    right = sum(E(m,a)*E(n,r-a) for a in range(r+1))
    return left, right

def D(m, n, r):
    left, right = products(m,n,r)
    return left-right

for t in range(1,16):
    assert sum(E(t,a) for a in range(t)) == factorial(t)
    if t >= 2:
        assert E(t,t-1)+E(t,t-2) == comb(2*t,t)//(t+1)

z = sp.Symbol("z")
def interpolate(values):
    d = len(values)-1
    scale = factorial(d)
    power = [0]*(d+1)
    falling = [1]
    newton = []
    for j in range(d+1):
        c = values[0]
        newton.append(c)
        for i, b in enumerate(falling):
            power[i] += c*(scale//factorial(j))*b
        falling = [u-j*v for u,v in zip([0]+falling, falling+[0])]
        values = [b-a for a,b in zip(values, values[1:])]
    return sp.Poly.from_list(power[::-1], z, domain=sp.ZZ), newton

stats = Counter()
positive_min = None
stable_min = None
example = None

def inspect(m,n,r):
    global positive_min
    left, right = products(m,n,r)
    v = left-right
    if v < 0:
        print("COUNTEREXAMPLE (m,n,r,degree,left,right,difference):",
              (m,n,r,m+n-r,left,right,v), flush=True)
        raise SystemExit
    if v > 0:
        item = (v,m,n,r,m+n-r)
        positive_min = item if positive_min is None else min(item,positive_min)
    return v

for r in range(2,15):
    d = 2*r-1
    scale = factorial(d)
    for m in range(2,33):
        N = max(m,2*r)
        for n in range(m,N):
            v = inspect(m,n,r)
            stats["direct triples"] += 1
            stats["direct zeros"] += v == 0
            stats["direct zeros in degrees >=3"] += v == 0 and m+n-r >= 3

        p, newton = interpolate([D(m,N+i,r) for i in range(d+1)])
        assert p.degree() == d and p.LC()*factorial(r) == scale*2*r
        assert p.eval(d+1) == scale*D(m,N+d+1,r)
        stats["stable rays"] += 1
        stats["all shifted power coefficients positive"] += all(c > 0 for c in p.all_coeffs())
        stats["all Newton coefficients positive"] += min(newton) > 0
        item = (newton[0],m,N,r)
        stable_min = item if stable_min is None else min(stable_min,item)

        roots = p.primitive()[1].intervals(inf=0,eps=sp.Rational(1,4))
        stats["rays with nonnegative real roots"] += bool(roots)
        stats["distinct nonnegative real roots summed over rays"] += len(roots)
        samples = {0}
        for (lo,hi), mult in roots:
            # Include integers in each root bracket and the nearest on either side.
            samples.update(range(max(0,int(sp.floor(lo))-1),int(sp.ceiling(hi))+2))
        for u in sorted(samples):
            v = inspect(m,N+u,r)
            assert scale*v == p.eval(u)
            stats["stable sign samples"] += 1
            stats["stable zero samples"] += v == 0

        if (m,r) == (2,3):
            example = (N,newton,[D(m,n,r) for n in range(m,N)])
    print("completed r =",r,flush=True)

print("TOTALS:",dict(stats))
print("least positive inspected (value,m,n,r,degree):",positive_min)
print("least stable starting value (value,m,N,r):",stable_min)
print("m=2,r=3 (N, forward differences at N, direct values before N):",example)
```
