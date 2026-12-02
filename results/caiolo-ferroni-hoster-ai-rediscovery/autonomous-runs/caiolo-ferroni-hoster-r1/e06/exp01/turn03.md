```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, gcd

# This run regenerates the coefficients; it needs no files from earlier runs.
B = 1 << 112
K = 5
# Each flag count has nonnegative Q-coefficients. At Q=1 it is bounded
# by the number of maximal flags at all q_i=2 (at most 84 covers per flat).
# Theorem 4.9 and flag inclusion-exclusion use fewer than 4^12 such terms.
assert 4**12 * 84**12 < B//2

@cache
def gauss(n,k,q):
    if k==0 or k==n:
        return 1
    return gauss(n-1,k-1,q) + q**k * gauss(n-1,k,q)

@cache
def side(d,e,c,q,p):
    F = sorted((i+j,i,j) for i in range(d+1) for j in range(e+1) if i+j<c)
    F.append((c,-1,-1))
    R = [f[0] for f in F]
    n = len(F)
    Z = [[0]*n for _ in F]
    for i,(_,a,b) in enumerate(F):
        for j in range(i,n):
            _,u,v = F[j]
            if j==n-1:
                Z[i][j] = 1
            elif u>=a and v>=b:
                Z[i][j] = (-1)**(u+v-a-b)*gauss(d-a,u-a,q)*gauss(e-b,v-b,p)
        if i<n-1:
            Z[i][-1] *= (-1)**(c-R[i])
    T = [[0]*n for _ in F]
    for i in reversed(range(n)):
        T[i][i] = 1
        for j in range(i+1,n):
            T[i][j] = -sum(Z[i][k]*T[k][j] for k in range(i+1,j+1)
                           if Z[i][k] and T[k][j])
    # T=Z(-1)^-1; rows of (T Z(-x))^h T by x-degree, aggregated by rank.
    rows = [T[0][:]] + [[0]*n for _ in range(K)]
    out = []
    for h in range(K+1):
        packed = []
        for row in rows:
            vals = [0]*(c+1)
            for s,v in zip(R,row):
                vals[s] += v
            packed.append(tuple((s,v) for s,v in enumerate(vals) if v))
        out.append(packed)
        m = K-h
        if not m:
            break
        z = [[0]*n for _ in range(m)]
        for k in range(m):
            for i,v in enumerate(rows[k]):
                if v:
                    for j in range(i,n):
                        u = k+R[j]-R[i]
                        if Z[i][j] and u<m:
                            z[u][j] += v*Z[i][j]
        rows = [[sum(z[k][i]*T[i][j] for i in range(j+1) if z[k][i] and T[i][j])
                 for j in range(n)] for k in range(m)]
    return out

def gamma(q):
    a,b = side(3,5,6,*q[:2]),side(4,5,7,*q[2:])
    C = [[0]*12 for _ in range(K+1)]
    for h in range(K+1):
        for k,row in enumerate(a[h]):
            for l in range(K-h-k+1):
                dest = C[h+k+l]
                for i,u in row:
                    for j,v in b[h][l]:
                        if i+j<12:
                            dest[i+j] += u*v
    for r in range(9,13):
        g = []
        for k in range((r-1)//2+1):
            hk = sum((-1)**(r-s+1)*(C[k][s] -
                     (C[k-r+s][s] if k>=r-s else 0)) for s in range(r))
            g.append(hk-sum(v*comb(r-1-2*j,k-j) for j,v in enumerate(g)))
        yield r,g

def unpack(n):
    p = []
    while n:
        v = (n+B//2)%B-B//2
        p.append(v)
        n = (n-v)//B
    assert 0<len(p)<=88
    return p

def ev(p,x):
    y = 0
    for v in reversed(p):
        y = y*x+v
    return y

def prim(p):
    p = list(p)
    while p and not p[-1]:
        p.pop()
    d = gcd(*p)
    return tuple(v//d for v in p) if d else ()

def variations(vals):
    s = [v>0 for v in vals if v]
    return sum(x!=y for x,y in zip(s,s[1:]))

@cache
def sturm(p):
    if len(p)==1:
        return 0,0
    assert p[0] and p[-1]
    seq = [p,prim(i*p[i] for i in range(1,len(p)))]
    while len(seq[-1])>1:
        u,v = seq[-2:]
        while len(u)>=len(v):
            h = len(u)-len(v)
            c,d = abs(v[-1]),u[-1]*(1 if v[-1]>0 else -1)
            u = prim(c*w-(d*v[i-h] if i>=h else 0) for i,w in enumerate(u))
        if not u:
            break
        seq.append(tuple(-w for w in u))
    n = variations([(-1)**(len(u)-1)*u[-1] for u in seq])-variations([u[0] for u in seq])
    return n,n+sturm(seq[-1])[1]

def weights(z,n):
    a,b = z.numerator,z.denominator
    return tuple(a**j*b**(n-j) for j in range(n+1))

@cache
def grid(n):
    mag = sorted({Fraction(k,8)*Fraction(2)**e for e in range(-18,20)
                  for k in range(8,16)})
    return [(-z,weights(-z,n)) for z in mag]

@cache
def separators(lc):
    n = len(lc)-1
    assert lc[0]>0 and lc[-1]>0 and sturm(lc)==(n,n)
    # Choose the grid point deepest inside each sign interval, measured
    # by the signed value relative to its absolute-term sum.
    runs = []
    for z,w in grid(n):
        terms = [v*u for v,u in zip(lc,w)]
        h = sum(terms)
        if not h:
            continue
        sign,quality = h>0,Fraction(abs(h),sum(map(abs,terms)))
        if not runs or runs[-1][0]!=sign:
            runs.append((sign,quality,z))
        elif quality>runs[-1][1]:
            runs[-1] = (sign,quality,z)
    if len(runs)==n+1:
        return tuple(v[2] for v in runs[1:-1])
    import sympy as sp
    p = sp.Poly.from_list(list(reversed(lc)), sp.Symbol("t"),domain=sp.ZZ)
    eps = sp.Rational(1,1024)
    while True:
        iv = [pair for pair,mul in p.intervals(eps=eps)]
        assert len(iv)==n
        pts = tuple(Fraction((a[1]+b[0])/2) for a,b in reversed(list(zip(iv,iv[1:]))))
        if all((-1)**i*sum(v*u for v,u in zip(lc,weights(z,n)))>0
               for i,z in enumerate(pts,1)):
            return pts
        eps /= 16

def onset(p):
    # For 0<=u<=2^-m, p(u) >= p(0) + sum_{p_i<0} p_i*2^(-mi).
    assert p[0]>0
    n,m = len(p)-1,1
    while sum((-v)<<(m*(n-i)) for i,v in enumerate(p) if v<0) >= p[0]<<(m*n):
        m += 1
    return m

tails,slopes,finite = Counter(),Counter(),Counter()
worst = example = None
for W in product(range(4),repeat=4):
    q = tuple(B**w if w else 2 for w in W)
    for r,packed in gamma(q):
        P = [unpack(v) for v in packed]
        n = len(P)-1
        D = [len(p)-1 for p in P]
        s = D[1]-D[0]
        assert all(d==D[0]+j*s for j,d in enumerate(D))
        slopes[r,s] += 1
        # F(u,z)=Q^-D[0] G(Q,Q^-s z), u=1/Q. Thus each z-coefficient
        # of F is simply the reversal of its Q-coefficient polynomial.
        R = [p[::-1] for p in P]
        lc = tuple(p[0] for p in R)
        edgecount = sturm(prim(lc))
        if edgecount!=(n,n):
            print("exceptional edge",W,r,D,lc,edgecount,flush=True)
            raise SystemExit
        zs = separators(prim(lc))
        checks = [R[0],R[-1]]
        for i,z in enumerate(zs,1):
            w = weights(z,n)
            checks.append([(-1)**i*sum(c*p[k] for c,p in zip(w,R) if k<len(p))
                           for k in range(max(D)+1)])
        m0 = max(map(onset,checks))
        tails[r,m0] += 1
        if worst is None or m0>worst[0]:
            worst = (m0,W,r,D,lc,[str(z) for z in zs])
        for m in range(1,m0):
            Q = 1<<m
            g = tuple(ev(p,Q) for p in P)
            count = sturm(prim(g))
            finite[r,count] += 1
            if count!=(n,n):
                print("FINITE EXCEPTION: weights,r,m,fields,G,negative distinct/multiplicity",
                      W,r,m,tuple(Q**w if w else 2 for w in W),g,count,flush=True)
                raise SystemExit
        if W==(0,1,3,2) and r==11:
            g = tuple(ev(p,2) for p in P)
            example = (W,r,D,lc,g,sturm(prim(g)),[str(z) for z in separators(prim(g))],
                       m0,[str(z) for z in zs])
print("edge slopes (rank,slope):",sorted(slopes.items()))
print("certified tails (rank,first m):",sorted(tails.items()))
print("finite Sturm below tails (rank,(distinct,multiplicity)):",sorted(finite.items()))
print("latest tail (first m,weights,rank,degrees,edge,tail separators):",worst)
print("example (weights,rank,degrees,edge,G at Q=2,Sturm,finite separators,first tail m,tail separators):",example)
```
