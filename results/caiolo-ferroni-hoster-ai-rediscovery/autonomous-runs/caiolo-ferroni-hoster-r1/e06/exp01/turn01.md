```python
from functools import cache
from itertools import product
from math import comb, gcd
from collections import Counter
import gzip, json, tempfile

# Extract all g_j(Q) exactly by balanced Kronecker substitution. In the
# flag-h expansion, each g_j is a signed sum of at most 2^(2r) flag counts.
# Each count has nonnegative Q-coefficients and at Q=1 is bounded by the
# number of maximal flags with all fields of size 2, at most 84^r.
BASE = 1 << 112
assert (1 << 24) * 84**12 < BASE // 2
K = 5

@cache
def gaussian(n, k, q):
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    return gaussian(n-1, k-1, q) + q**k * gaussian(n-1, k, q)

@cache
def side(d, e, cap, q, p):
    flats = sorted(((i+j, i, j) for i in range(d+1)
                    for j in range(e+1) if i+j < cap))
    flats.append((cap, -1, -1))
    R = [f[0] for f in flats]
    n = len(R)
    N = [[0]*n for _ in R]
    for i, (_, a, b) in enumerate(flats):
        for j in range(i, n):
            _, c, f = flats[j]
            if j == n-1:
                N[i][j] = 1
            elif c >= a and f >= b:
                N[i][j] = gaussian(d-a, c-a, q)*gaussian(e-b, f-b, p)
    # T = Z(-1)^(-1).
    T = [[0]*n for _ in R]
    for i in reversed(range(n)):
        T[i][i] = 1
        for j in range(i+1, n):
            T[i][j] = -sum((-1)**(R[k]-R[i])*N[i][k]*T[k][j]
                           for k in range(i+1, j+1) if N[i][k] and T[k][j])
    # Bottom row of (T Z(-x))^h T, aggregated by ending rank and x-degree.
    rows = [T[0][:]] + [[0]*n for _ in range(K)]
    out = []
    for h in range(K+1):
        packed = []
        for row in rows:
            vals = [0]*(cap+1)
            for s, v in zip(R, row):
                vals[s] += v
            packed.append(tuple((s,v) for s,v in enumerate(vals) if v))
        out.append(packed)
        if h == K:
            break
        m = K-h
        z = [[0]*n for _ in range(m)]
        for k in range(m):
            for i, v in enumerate(rows[k]):
                if v:
                    for j in range(i,n):
                        delta = R[j]-R[i]
                        if N[i][j] and k+delta < m:
                            z[k+delta][j] += v * ((-1)**delta*N[i][j])
        rows = [[sum(z[k][i]*T[i][j] for i in range(j+1)
                     if z[k][i] and T[i][j]) for j in range(n)]
                for k in range(m)]
    return out, R, N

def gammas(qs):
    a = side(3,5,6,*qs[:2])[0]
    b = side(4,5,7,*qs[2:])[0]
    # A^{-1}=(1-x) sum_h x^h (T Z(-x))^h T. Each summand factors
    # across the direct sum. Top elimination supplies (-1)^(d+1)[d]_x.
    C = [[0]*12 for _ in range(K+1)]
    for h in range(K+1):
        for k, row in enumerate(a[h]):
            for l in range(K-h-k+1):
                dest = C[h+k+l]
                for i,u in row:
                    for j,v in b[h][l]:
                        if i+j < 12:
                            dest[i+j] += u*v
    result = []
    for r in range(9,13):
        g = []
        for k in range((r-1)//2+1):
            hk = sum((-1)**(r-s+1)*(C[k][s] -
                     (C[k-r+s][s] if k >= r-s else 0)) for s in range(r))
            g.append(hk - sum(v*comb(r-1-2*j,k-j) for j,v in enumerate(g)))
        result.append(g)
    return result

def unpack(n):
    out = []
    while n:
        v = n % BASE
        if v > BASE//2:
            v -= BASE
        out.append(v)
        n = (n-v)//BASE
    assert 0 < len(out) <= 88
    return out

def ev(p, x):
    s = 0
    for v in reversed(p):
        s = s*x + v
    return s

def primitive(a):
    while a and not a[-1]:
        a.pop()
    if not a:
        return a
    g = gcd(*a)
    return [v//g for v in a]

def variations(a):
    signs = [v > 0 for v in a if v]
    return sum(i != j for i,j in zip(signs,signs[1:]))

@cache
def roots(c):
    # Counts on (-infinity,0): distinct, then with multiplicity.
    assert c[0] and c[-1]
    if len(c) == 1:
        return 0,0
    seq = [primitive(list(c)), primitive([i*c[i] for i in range(1,len(c))])]
    while len(seq[-1]) > 1:
        a, b = seq[-2][:], seq[-1]
        while len(a) >= len(b):
            shift = len(a)-len(b)
            scale, lead = abs(b[-1]), a[-1]*(1 if b[-1]>0 else -1)
            a = primitive([scale*v-(lead*b[i-shift] if i>=shift else 0)
                           for i,v in enumerate(a)])
        if not a:
            break
        seq.append([-v for v in a])
    distinct = (variations([(-1)**(len(p)-1)*p[-1] for p in seq])
                - variations([p[0] for p in seq]))
    return distinct, distinct + roots(tuple(seq[-1]))[1]

def edges(P):
    deg = [len(p)-1 for p in P]
    hull = []
    for j in range(len(P)):
        while len(hull) >= 2:
            a,b = hull[-2:]
            if (deg[b]-deg[a])*(j-b) > (deg[j]-deg[b])*(b-a):
                break
            hull.pop()
        hull.append(j)
    for a,b in zip(hull,hull[1:]):
        c = tuple(P[j][-1] if (deg[j]-deg[a])*(b-a)==(deg[b]-deg[a])*(j-a)
                  else 0 for j in range(a,b+1))
        yield a,b,deg[b]-deg[a],c

def direct(qs,r,x):
    _, U, N = side(3,5,6,*qs[:2])
    _, V, L = side(4,5,7,*qs[2:])
    flats = sorted(((u+v,i,j) for i,u in enumerate(U) for j,v in enumerate(V)
                    if u+v < r), reverse=True)
    A = [(-1)**d * sum(x**i for i in range(d+1)) for d in range(r+1)]
    P = {}
    for s,i,j in flats:
        P[i,j] = (-x)**(r-s)-A[r-s]-sum(
            N[i][k]*L[j][l]*A[U[k]+V[l]-s]*v
            for (k,l),v in P.items() if N[i][k] and L[j][l])
    return P[0,0]

sample = (2,4,8,2)
for r,g in enumerate(gammas(sample),9):
    assert direct(sample,r,2) == sum(v*2**j*3**(r-1-2*j) for j,v in enumerate(g))

archive = []
edata, fdata = Counter(), Counter()
exceptional = []
example = None
for W in product(range(4), repeat=4):
    qs = tuple(BASE**w if w else 2 for w in W)
    for r, packed in enumerate(gammas(qs),9):
        P = [unpack(n) for n in packed]
        archive.append((W,r,P))
        profile = []
        for a,b,d,c in edges(P):
            distinct,total = roots(c)
            edata[r,b-a,distinct,total] += 1
            profile.append((a,b,d,c,distinct,total))
            if total < b-a:
                exceptional.append((W,r,P))
        for m in (1,2,3,4):
            g = tuple(ev(p,1<<m) for p in P)
            distinct,total = roots(g)
            fdata[r,m,distinct,total] += 1
            if total != len(g)-1:
                print("FINITE COUNTEREXAMPLE",W,r,m,g,"negative distinct/mult",distinct,total,
                      "q",tuple(2**(m*w) if w else 2 for w in W),flush=True)
                raise SystemExit
        if W == (0,1,3,2) and r == 11:
            example = (W,r,tuple(len(p)-1 for p in P),profile,
                       tuple(ev(p,2) for p in P))
print("edge histogram (r,width,distinctNegative,negativeWithMultiplicity):",sorted(edata.items()))
print("finite histogram (r,m,distinctNegative,negativeWithMultiplicity):",sorted(fdata.items()))
print("example W,r,degrees,edges,G_at_Q=2:",example)
seen = set()
for W,r,P in exceptional:
    if (W,r) in seen:
        continue
    seen.add((W,r))
    for m in range(5,129):
        g = tuple(ev(p,1<<m) for p in P)
        distinct,total = roots(g)
        if total != len(g)-1:
            print("FINITE COUNTEREXAMPLE",W,r,m,g,"negative distinct/mult",distinct,total,
                  "q",tuple(2**(m*w) if w else 2 for w in W),flush=True)
            raise SystemExit
print("nonreal-limit parameters",len(seen))
with tempfile.NamedTemporaryFile(prefix="nested_pg_gamma_",suffix=".json.gz",delete=False) as f:
    with gzip.open(f, "wt", encoding="ascii") as z:
        json.dump(archive,z,separators=(",",":"))
    print("exact coefficient archive",f.name)
```
