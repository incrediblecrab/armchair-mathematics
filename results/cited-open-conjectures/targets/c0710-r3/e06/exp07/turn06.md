```python
from itertools import combinations
from functools import reduce, lru_cache
from math import gcd, isqrt
from sympy import divisors, factorint

Q = 10**14
N = 222
records = [
    (24, 1),
    (24, -263),
    (1560, -191),
    (221381160, 8871218692561),
    (130504920, -14493620231),
    (306662664, 108561197497),
    (734894160, -121303641359),
    (2088832757040, -379909553383439),
    (82380970657480, -12554518011820391),
    (31905265903560, -5346510233921639),
]

def hits(a, q):
    out = []
    for h in range(N):
        v = a+h*q
        if v >= 0 and (y := isqrt(v))**2 == v:
            out.append((h,y))
    return out

shapes = set()
for q,a in records:
    pts = hits(a,q)
    print("verified (q,a,count):", (q,a,len(pts)),
          "index:root" if q > 1536 else "", pts if q > 1536 else "")
    for (_,x), *tail in combinations(pts,4):
        ds = [y-x for _,y in tail]
        t = reduce(gcd,ds)
        shapes.add(tuple(d//t for d in ds))
assert len(hits(1,24)) == 24 and 1+222*24 == 73**2

# Exhaust every positive integer rescaling of each of these offset shapes;
# unlike a bounded scan of t, this has a certified finite stopping point.
# For offsets t*d (gcd of the three d's is 1), write q=h*m, t=h*s,
# gcd(m,s)=1. Then m | d*(2*x+t*d), and elimination gives m | t*G.
# gcd(m,t) divides 2: for each prime p in the gcd choose a unit d mod p.
# An odd p would divide x, and 4 dividing the gcd would force 2 | x.
# Hence m | 2*G. The small-block bound gives 64*h*s^2*D^2 <= 221*m.
def intersect(R, M, r, m):
    g = gcd(M,m)
    if (r-R)%g:
        return None
    n = m//g
    return R + M*((r-R)//g*pow(M//g,-1,n)%n), M*n

@lru_cache(None)
def unity(q):
    r = 1
    for p,e in factorint(q).items():
        r *= (2**min(2,e-1) if p==2 else 2)
    return r

seeds = set()
moduli = set()
surv_shapes = 0
param_count = 0
for ds in sorted(shapes):
    D = ds[-1]
    G = reduce(gcd,(i*j*(j-i) for i,j in combinations(ds,2)))
    den = 64*D*D
    if 2*G*(221*(2*G)//den) <= Q:
        continue
    surv_shapes += 1
    for m in map(int,divisors(2*G)):
        h0 = Q//m+1
        for s in range(1,isqrt(221*m//(den*h0))+1):
            if gcd(m,s)!=1:
                continue
            for h in range(h0,221*m//(den*s*s)+1):
                q,t = h*m,h*s
                param_count += 1
                if gcd(m,t)>2 or unity(q)<25:
                    continue
                z = (0,1)
                for d in ds:
                    c = gcd(2*d,m)
                    if t*d*d%c:
                        z = None
                        break
                    v = m//c
                    u = (-t*d*d//c)*pow(2*d//c,-1,v)%v
                    z = intersect(*z,u,v)
                    if z is None:
                        break
                if z is None:
                    continue
                span = t*D
                xmax = (221*q-span**2)//(2*span)
                for x in range(z[0],xmax+1,z[1]):
                    if gcd(x,q)!=1:
                        continue
                    assert all(t*d*(2*x+t*d)%q==0 for d in ds)
                    w = span*(2*x+span)//q
                    assert 3<=w<=221 and 64*span**2<=221*q
                    seeds.add((q,x,w))
                    moduli.add(q)

windows = 0
best = None
for q,x,w in sorted(seeds):
    low = w-221
    pref = [0]
    for k in range(low,222):
        v = x*x+k*q
        pref.append(pref[-1]+int(v>=0 and isqrt(v)**2==v))
    for j in range(1-low):
        windows += 1
        n = pref[j+222]-pref[j]
        a = x*x+(low+j)*q
        if best is None or n>best[0]:
            best = (n,q,a)
        if n>=25:
            print("WIN", N,q,a,hits(a,q), "benchmark",len(hits(1,24)))
            raise SystemExit
print("distinct primitive offset shapes, with possible q above ceiling, (m,s,h) tested:",
      len(shapes),surv_shapes,param_count)
print("strictly above 10^14: distinct realized q, endpoint seeds, windows with multiplicity:",
      len(moduli),len(seeds),windows)
if moduli:
    print("modulus range:",min(moduli),max(moduli))
    print("best (hits,q,a) with certificate:",best,hits(best[2],best[1]))
```
