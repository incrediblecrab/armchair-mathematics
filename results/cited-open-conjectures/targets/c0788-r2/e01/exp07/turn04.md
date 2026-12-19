```python
from math import gcd
from random import Random

def bezout(a, b):
    # Work with |b| so the gcd is positive even for negative slope differences.
    g, h, x, X, y, Y = a, abs(b), 1, 0, 0, 1
    while h:
        t = g // h
        g, h, x, X, y, Y = h, g-t*h, X, x-t*X, Y, y-t*Y
    y = -y if b < 0 else y
    assert a*x + b*y == g == gcd(a,b)
    return g, x, y

def indices(m, k, r):
    delta = (r - k*(k-1)//2) % m
    if not k:
        assert delta == 0
        return []
    z, rem = divmod(delta, k)
    out = [i+z+(i >= k-rem) for i in range(k)]
    assert out[-1] < m and sum(out) % m == r % m
    return out

def mixed_witness(m, a, b):
    n = 4*m
    coeff = [2*(v-b[0]) for v in b[1:]]
    d = gcd(m, *coeff)
    assert d < m
    s = [2*d]*4 if m % 2 == 0 else [d, 2*d, 3*d, 2*d]
    assert all(0 < t < 2*m and t%d == 0 for t in s) and sum(s) == 8*d
    p = [t//2 for t in s]
    odds = [j for j in range(4) if s[j]%2]
    for j in odds[:len(odds)//2]:
        p[j] += 1
    q = [t-i for t,i in zip(s,p)]
    assert sum(p) == sum(q) == 4*d
    X = 2*m - sum(j*t for j,t in enumerate(s))
    assert X % 4 == 0
    R = X//4
    assert (2*R)%d == 0
    rhs = d - sum(v*t for v,t in zip(a,s)) - 2*b[0]*R
    assert rhs % d == 0
    g, weights = m, []
    for c in coeff:
        g, x, y = bezout(g, c)
        weights = [x*t for t in weights] + [y]
    assert g == d and (sum(t*c for t,c in zip(weights,coeff))-d)%m == 0
    r = [(t*(rhs//d)) % m for t in weights]
    r = [(R-sum(r)) % m] + r
    points = []
    for j in range(4):
        rp, rq = p[j]*(p[j]-1)//2, q[j]*(q[j]-1)//2
        if 0 < p[j] < m:
            rp = r[j]-rq
        else:
            assert 0 < q[j] < m
            rq = r[j]-rp
        removed = set(indices(m,p[j],rp))
        added = indices(m,q[j],rq)
        points.extend(((j+4*t)%n, (4*a[j]+8*b[j]*t)%n)
                      for t in range(m) if t not in removed)
        points.extend(((-j-4*t)%n, (1-4*a[j]-8*b[j]*t)%n) for t in added)
    assert len(points) == len(set(points)) == n
    assert all(sum(c)%n == 0 for c in zip(*points))
    return points

rng = Random(260304)
patterns = witnesses = 0
for m in range(2,257):
    period = m//gcd(2,m)
    for d in range(1,m):
        if m%d or d%gcd(2,m):
            continue
        patterns += 1
        for mult in ([1,0,0],[6,10,15],[rng.randrange(m),1,rng.randrange(m)]):
            base = rng.randrange(period)
            step = d//gcd(2,m)
            b = [base]+[(base+step*t)%period for t in mult]
            assert gcd(m,*(2*(v-base) for v in b)) == d
            a = [rng.randrange(m) for _ in range(4)]
            mixed_witness(m,a,b)
            witnesses += 1
print("mixed slopes: m<=256, (m,d) patterns =",patterns,
      "explicit squarefree n-point witnesses verified =",witnesses)
m, a, b = 5, (3,1,4,0), (1,3,2,0)
T = sorted(mixed_witness(m,a,b))
print("example: m,a,b =",m,a,b,"T =",T,"integer sum =",tuple(map(sum,zip(*T))))
```
