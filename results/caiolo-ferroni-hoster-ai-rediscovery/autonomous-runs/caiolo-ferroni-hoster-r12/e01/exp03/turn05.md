```python
from math import comb, cos, pi
from time import monotonic
import sympy as sp

# For q large, separate the roots by rational test points in y=t/q.
# Prove the signs on the whole tail q>=Q by integer Horner inequalities,
# then check the finitely many smaller prime powers separately.
R = 28
start = monotonic()
t = sp.Symbol("t")

# Bound the coefficient l1 norms before Kronecker substitution in q.
L = [1]
maxnorm = 1
for r in range(1, R+1):
    L.append(1+sum(comb(r,i)*(i+1)*L[r-i] for i in range(1,r+1)))
    bounds = []
    for j in range((r-1)//2+1):
        bounds.append(2*L[r]+sum(comb(r-1-2*i,j-i)*a for i,a in enumerate(bounds)))
    maxnorm = max(maxnorm, *bounds)
bits = 8*((maxnorm.bit_length()+9)//8)
base = 1 << bits
mask = base-1

def unpack(v):
    assert v >= 0
    p = []
    while v:
        a = v & mask
        if a >= base//2:
            a -= base
        p.append(a)
        v = (v-a) >> bits
    return p or [0]

def evalp(p, x):
    v = 0
    for a in reversed(p):
        v = v*x+a
    return v

def tail_ok(p, Q):
    # If all Horner prefixes are positive at Q, by induction each is
    # positive and nondecreasing on [Q,infinity).
    v = 0
    for a in reversed(p):
        v = v*Q+a
        if v <= 0:
            return False
    return True

def primepowers(n):
    out = set()
    for p in sp.primerange(2,n):
        a = p
        while a < n:
            out.add(a)
            a *= p
    return sorted(out)

def check_at(g, probes):
    m = len(g)-1
    if not (g[0] > 0 and g[-1] > 0):
        return False
    for i,(a,b) in enumerate(probes,1):
        v = g[-1]
        power = 1
        for c in reversed(g[:-1]):
            power *= b
            v = a*v+c*power
        if (-1)**i*v <= 0:
            return False
    return len(probes) == m-1

B, F = [[1]], [[1]]
for r in range(1,R+1):
    row = B[-1]
    B.append([1]+[row[i-1]+(row[i] << (bits*i)) for i in range(1,r)]+[1])
    af = [None]
    for i in range(1,r+1):
        col = [0]*(r+2)
        for j,c in enumerate(F[r-i]):
            v = (-1)**i*c
            col[j] += v
            col[j+i+1] -= v
        for j in range(1,r+1):
            col[j] += col[j-1]
        af.append(col[:r+1])
    f = [(-1)**r*int(j == r)-sum(B[r][i]*af[i][j] for i in range(1,r+1))
         for j in range(r+1)]
    assert f.pop() == 0
    F.append(f)
    if r < 15:
        continue
    m = (r-1)//2
    roots = [-1/(4*cos(k*pi/r)**2) for k in range(1,m+1)]
    den = 65536
    sep = [round(den*(a+b)/2) for a,b in zip(roots,roots[1:])]
    assert 0 > sep[0] and all(a>b for a,b in zip(sep,sep[1:]))
    cache, maxQ, finite = {}, 0, 0
    for s in range(r):
        packed = []
        for j in range(m+1):
            h = f[j]+sum(B[s][i]*af[i][j] for i in range(1,s+1))
            packed.append(h-sum(comb(r-1-2*i,j-i)*v for i,v in enumerate(packed)))
        cols = [unpack(v) for v in packed]
        polys = [cols[0], cols[-1]]
        for k,a in enumerate(sep,1):
            p = [0]*max(i+len(c) for i,c in enumerate(cols))
            for i,c in enumerate(cols):
                w = (-1)**k*a**i*den**(m-i)
                for j,v in enumerate(c):
                    p[i+j] += w*v
            while p and not p[-1]:
                p.pop()
            assert p and p[-1] > 0, (r,s,k)
            polys.append(p)
        Q = 2
        while not all(tail_ok(p,Q) for p in polys):
            Q *= 2
        maxQ = max(maxQ,Q)
        for q in primepowers(Q):
            g = [evalp(c,q) for c in cols]
            probes = cache.get(q, [(q*a,den) for a in sep])
            if not check_at(g,probes):
                G = sp.Poly.from_list(g[::-1], t, domain=sp.ZZ)
                iv = G.intervals()
                if sum(mult for (lo,hi),mult in iv if hi<=0) != m:
                    if G.count_roots(-sp.oo,0) != G.sqf_part().degree():
                        print("COUNTEREXAMPLE (r,s,q)", (r,s,q),
                              "gamma ascending", g, "isolations", iv, flush=True)
                        raise SystemExit
                if len(iv) == m and all(hi<=0 for (lo,hi),mult in iv):
                    coords = [ab for ab,mult in reversed(iv)]
                    mid = [(u[0]+v[1])/2 for u,v in zip(coords,coords[1:])]
                    probes = [(int(z.p),int(z.q)) for z in mid]
                    if check_at(g,probes):
                        cache[q] = probes
            finite += 1
        if monotonic()-start > 235:
            print("TIME: certified rank",r,"for s=0..",s,
                  "all prime powers; max tail threshold",maxQ,flush=True)
            raise SystemExit
    print("ALL PRIME POWERS certified rank",r,"all s=0..",r-1,
          "largest all-real-q tail threshold",maxQ,
          "finite (s,q) checks",finite,"elapsed",int(monotonic()-start),flush=True)
```
