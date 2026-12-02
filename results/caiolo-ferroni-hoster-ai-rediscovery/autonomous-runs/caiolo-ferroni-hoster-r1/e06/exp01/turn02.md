```python
import gzip, json
from collections import Counter
from functools import cache
from math import gcd
from fractions import Fraction
import sympy as sp

with gzip.open("/tmp/nested_pg_gamma_wn7hdnwg.json.gz", "rt") as f:
    archive = json.load(f)
assert len(archive) == 1024
t = sp.Symbol("t")

def ev(p, x):
    y = 0
    for v in reversed(p):
        y = y*x + v
    return y

def at(p, z):
    a,b = z.as_integer_ratio()
    n = len(p)-1
    return sum(c*a**j*b**(n-j) for j,c in enumerate(p))

@cache
def separators(lc):
    n = len(lc)-1
    # Prefer small rational witnesses. Use isolation if the grid misses a gap.
    grid = sorted({Fraction(k,4) * Fraction(2)**e
                   for e in range(-20,21) for k in (4,5,6,7)})
    out = []
    for z in grid:
        if (-1)**(1+len(out))*at(lc,-z) > 0:
            out.append(-z)
            if len(out)==n-1:
                return tuple(out)
    poly = sp.Poly.from_list(list(reversed(lc)), t, domain=sp.ZZ)
    eps = sp.Rational(1,1024)
    while True:
        iv = poly.intervals(eps=eps)
        assert len(iv)==n and all(m==1 and a<0 and b<=0 for (a,b),m in iv)
        out = tuple(Fraction((a[1]+b[0])/2)
                    for (a,_),(b,_) in reversed(list(zip(iv,iv[1:]))))
        if all((-1)**i*at(lc,z)>0 for i,z in enumerate(out,1)):
            return out
        eps /= 16

def primitive(p):
    while p and not p[-1]:
        p.pop()
    d = gcd(*p)
    return [v//d for v in p] if d else []

def changes(values):
    sig = [v>0 for v in values if v]
    return sum(x!=y for x,y in zip(sig,sig[1:]))

def sturm(p):
    assert p[0] and p[-1]
    if len(p)==1:
        return (0,0)
    seq = [primitive(list(p)),primitive([i*p[i] for i in range(1,len(p))])]
    while len(seq[-1])>1:
        u,v = seq[-2][:],seq[-1]
        while len(u)>=len(v):
            h = len(u)-len(v)
            c,d = abs(v[-1]),u[-1]*(1 if v[-1]>0 else -1)
            u = primitive([c*w - (d*v[i-h] if i>=h else 0)
                           for i,w in enumerate(u)])
        if not u:
            break
        seq.append([-w for w in u])
    n = changes([(-1)**(len(u)-1)*u[-1] for u in seq])-changes([u[0] for u in seq])
    return n,n+sturm(seq[-1])[1]

def tail(p):
    # p(u)>0 on [0,2^-m] if its negative nonconstant terms, bounded
    # in magnitude at the right endpoint, cannot cancel p(0).
    assert p[0]>0
    n = len(p)-1
    m = 1
    while sum((-v) << (m*(n-i)) for i,v in enumerate(p) if v<0) >= p[0] << (m*n):
        m += 1
    return m

tails, slopes, small = Counter(), Counter(), Counter()
example = worst = None
for W,r,P in archive:
    n = len(P)-1
    deg = [len(p)-1 for p in P]
    s = deg[1]-deg[0]
    assert deg==[deg[0]+j*s for j in range(n+1)]
    slopes[r,s] += 1
    # F(u,z)=Q^-deg[0] G(Q,Q^-s z), u=1/Q.
    R = [p[::-1] for p in P]
    lc = tuple(p[0] for p in R)
    zs = separators(tuple(primitive(list(lc))))
    checks = [R[0],R[-1]]
    for i,z in enumerate(zs,1):
        a,b = z.as_integer_ratio()
        weights = [(-1)**i*a**j*b**(n-j) for j in range(n+1)]
        checks.append([sum(w*p[h] for p,w in zip(R,weights) if h<len(p))
                       for h in range(max(deg)+1)])
    m0 = max(map(tail,checks))
    tails[r,m0] += 1
    if worst is None or m0>worst[0]:
        worst = (m0,W,r,[str(z) for z in zs])
    for m in range(1,m0):
        g = tuple(ev(p,1<<m) for p in P)
        count = sturm(g)
        small[r,count] += 1
        if count!=(n,n):
            print("EXCEPTION",W,r,m,g,"distinct,with multiplicity",count,flush=True)
            raise SystemExit
    if W==[0,1,3,2] and r==11:
        g = tuple(ev(p,2) for p in P)
        sep = separators(tuple(primitive(list(g))))
        example = (W,r,deg,lc,g,[str(z) for z in sep],
                   [int(sp.sign(at(g,z))) for z in sep],sturm(g),m0)
print("Slopes by rank:",sorted(slopes.items()))
print("Certified tail onset m by rank:",sorted(tails.items()))
print("Finite Sturm checks below respective tails:",sorted(small.items()))
print("Largest onset m, weights, r, tail separators:",worst)
print("Example W,r,degrees,edge,G(Q=2),finite separators/signs,finite Sturm count,tail onset:",example)
```
