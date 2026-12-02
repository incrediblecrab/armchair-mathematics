```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from itertools import product
from math import comb, gcd
from time import monotonic

def direct_sample():
    q = 3
    def projective(n):
        for v in product(range(q), repeat=n):
            if next((a for a in v if a), 0) == 1:
                yield v
    pts = [v for v in projective(5)
           if (sum(x*x for x in v[:3]) + 2*v[3]**2) % q == 0]
    top = (1 << len(pts)) - 1
    flats = {top}
    for normal in projective(5):
        h = sum(1 << i for i,v in enumerate(pts)
                if sum(a*b for a,b in zip(normal,v)) % q == 0)
        flats.update([f & h for f in flats])
    def rank(mask):
        basis = {}
        for i,v in enumerate(pts):
            if not (mask >> i) & 1:
                continue
            w = list(v)
            for j in range(5):
                if not w[j]:
                    continue
                if j not in basis:
                    basis[j] = [(x*pow(w[j],-1,q)) % q for x in w]
                    break
                c = w[j]
                w = [(x-c*y) % q for x,y in zip(w,basis[j])]
        return len(basis)
    rk = {f:rank(f) for f in flats}
    fs = sorted(flats, key=lambda f:(rk[f],f))
    mu, H = {}, {}
    for idx,t in enumerate(fs):
        if not idx:
            mu[t], H[t] = {t:1}, (1,)
            continue
        below = [s for s in fs[:idx] if s & t == s]
        raw = {s:[0]*(rk[t]-rk[s]+1) for s in below}
        for v in below:
            for s,m in mu[v].items():
                raw[s][rk[v]-rk[s]] += m
        mu[t] = {t:1}
        h = [0]*rk[t]
        for s,a in raw.items():
            mu[t][s] = a[-1] = -sum(a)
            twist = (-1)**(rk[t]-rk[s])
            b = 0
            for j,c in enumerate(a[:-1]):
                b -= twist*c
                for i,z in enumerate(H[s]):
                    h[i+j] += b*z
            assert b == twist*a[-1]
        H[t] = tuple(h)
    print("Explicit columns, intersections of all ambient hyperplanes, literal"
          " characteristic-kernel inversion:", sorted(Counter(rk.values()).items()),
          "mu(0,1)", mu[top][0], "H", H[top], flush=True)
    assert H[top] == (4374,37308,70728,37308,4374)

direct_sample()

N = 24
W = [tuple((-1)**(j+i)*comb(j-i,i) for i in range(j//2+1)) for j in range(N+1)]

def primitive(p):
    while p and p[-1] == 0:
        p.pop()
    if not p:
        return p
    c = gcd(*p)
    return [v//c for v in p] if c != 1 else p

def negrem(p,b):
    p = list(p)
    while len(p) >= len(b):
        k, a, c = len(p)-len(b), p[-1], b[-1]
        g = gcd(a,c)
        scale, sub = abs(c)//g, (a if c > 0 else -a)//g
        p = [scale*v for v in p]
        for i,v in enumerate(b):
            p[k+i] -= sub*v
        p = primitive(p)
    return [-v for v in p]

def sturm(g):
    p = primitive(list(g))
    zeros = 0
    while p and not p[0]:
        p = p[1:]
        zeros += 1
    assert p
    deg = len(p)-1
    if not deg:
        return zeros,0,0,0,0
    seq = [p, primitive([i*p[i] for i in range(1,len(p))])]
    while (c := negrem(seq[-2],seq[-1])):
        seq.append(c)
    gd = len(seq[-1])-1
    if gd:
        from sympy import Poly, symbols
        sf = Poly.from_list(p[::-1],symbols("t")).sqf_part()
        _,sd,_,vm,vz = sturm([int(v) for v in sf.all_coeffs()[::-1]])
        assert sd == deg-gd
        return zeros,sd,gd,vm,vz
    def var(a):
        s = [v>0 for v in a if v]
        return sum(x!=y for x,y in zip(s,s[1:]))
    return zeros,deg,0,var([s[-1]*(-1)**(len(s)-1) for s in seq]),var([s[0] for s in seq])

def combine(sums,m):
    out = [0]*(m//2+1)
    for k in range(min(m+1,len(sums))):
        for i,v in enumerate(sums[k]):
            for j,w in enumerate(W[m-k]):
                out[i+j] += v*w
    return tuple(out)

def screen(q):
    start = monotonic()
    eta = (-1)**((q-1)//2)
    @cache
    def gauss(n,k):
        if k in (0,n):
            return 1
        return gauss(n-1,k-1)+q**k*gauss(n-1,k)
    def dets(k):
        return (1,-1) if k else (1,)
    def flat(k,s):
        return k == 0 or k > 2 or (k == 2 and s == eta)
    @cache
    def norms(k,s,u):
        # Number of vectors of any one fixed nonzero norm of character u.
        if k == 0:
            return 0
        m = k//2
        if k % 2:
            return q**(k-1) + eta**m*s*u*q**m
        return q**(k-1) - eta**m*s*q**(m-1)
    @cache
    def frames(k,s,b,u):
        if not b:
            return 1
        return (norms(k,s,u)*frames(k-1,s*u,b-1,1))
    @cache
    def quotient(k,s):
        out = []
        l,nl = 0,1
        while nl:
            h,z = k-2*l,s*eta**l
            for b in range(h+1):
                for u in dets(b):
                    v,rem = divmod(frames(h,z,b,u),frames(b,u,b,u))
                    assert rem == 0
                    if v:
                        out.append((l,b,u,nl*v))
            iso = q**h-1 - ((q-1)//2)*(norms(h,z,1)+norms(h,z,-1))
            nl,rem = divmod(nl*iso,q**(l+1)-1)
            assert rem == 0
            l += 1
        return out

    J = {}
    hist = defaultdict(Counter)
    closest_nonzero = {}
    fails = []
    for n in range(N+1):
        for k in range(n+1):
            a = n-k
            for s in dets(k):
                if not flat(k,s):
                    continue
                key = (a,k,s)
                counts = Counter()
                totals = [0]*(n+1)
                for l,b,u,c in quotient(k,s):
                    for e in range(a+1):
                        z = c*gauss(a,e)*q**((a-e)*(l+b))
                        totals[e+l+b] += z
                        if flat(b,u):
                            counts[e+l,b,u] += z
                assert totals == [gauss(n,d) for d in range(n+1)]
                assert counts.pop(key) == 1
                sums = [[0]*(d//2+1) for d in range(n)]
                for T,z in counts.items():
                    row = sums[T[0]+T[1]]
                    for i,v in enumerate(J[T]):
                        row[i] += z*v
                J[key] = (1,) if not n else tuple(-v for v in combine(sums,n))
                for r in range(5,n+1):
                    g = combine(sums,r-1)
                    d = (r-1)//2
                    sig = sturm(g)
                    hist[r][sig] += 1
                    if sig != (0,d,0,d,0):
                        fails.append((q,n,key,r,g,sig))
                    if k and r <= 6:
                        rat = Fraction(g[1]**2,4*g[0]*g[2])
                        if r not in closest_nonzero or rat < closest_nonzero[r][0]:
                            closest_nonzero[r] = (rat,n,key,g)
                    if (q,n,a,k,s,r) == (3,5,1,4,-1,5):
                        assert g == (4374,19812,4860)
    print("q",q,"r=5..24 counts",
          [sum(hist[r].values()) for r in range(5,N+1)],
          "departures from maximal/simple/negative",len(fails),
          "first",fails[:1],"seconds",round(monotonic()-start,1),flush=True)
    for r,(v,n,T,g) in closest_nonzero.items():
        print("nonzero-Q minimum B^2/(4AC)",q,r,v,"n,(a,k,det)",n,T,"gamma",g,flush=True)

for q in (3,5,7,9,11):
    screen(q)
```
