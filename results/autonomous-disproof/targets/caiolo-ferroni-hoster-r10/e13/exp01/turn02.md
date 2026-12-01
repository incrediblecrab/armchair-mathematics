```python
from itertools import product, combinations
from functools import cache
from fractions import Fraction
from math import comb, factorial, floor, log2, sqrt
from collections import Counter
import numpy as np

def mask(S):
    return sum(1 << i for i in S)

def zeta(a, N):
    for i in range(N):
        b = a.reshape(-1, 2 << i)
        b[:, 1 << i:] += b[:, :1 << i]
    return a

# Compute all restrictions to the fourth line simultaneously. For a cyclic
# U, the interval from its complement to the dual top depends only on U.
def actual(q, cols):
    N = len(cols)
    Z = 1 << N
    def norm(v):
        c = pow(next(a % q for a in v if a % q), -1, q)
        return tuple(a*c % q for a in v)
    idx = {norm(v): 1 << i for i,v in enumerate(cols)}
    assert len(idx) == N
    rank = np.full(Z, 4, dtype=np.int16)
    def mark(flats, r):
        for F in flats:
            U = F
            while U:
                rank[U] = r
                U = (U-1) & F
    planes = set()
    for i in range(4):
        for tail in product(range(q), repeat=3-i):
            a = (0,)*i + (1,) + tail
            planes.add(mask(j for j,v in enumerate(cols)
                            if sum(b*c for b,c in zip(a,v)) % q == 0))
    mark(planes, 3)
    lines = set()
    for j,k in combinations(range(N), 2):
        u,v = cols[j],cols[k]
        L = 1 << k
        for t in range(q):
            L |= idx.get(norm(tuple(a+t*b for a,b in zip(u,v))), 0)
        lines.add(L)
    mark(lines, 2)
    rank[[1 << j for j in range(N)]] = 1
    rank[0] = 0
    cyclic = np.ones(Z, dtype=bool)
    for i in range(N):
        r = rank.reshape(-1, 2 << i)
        cyclic.reshape(-1, 2 << i)[:, 1 << i:] &= r[:, 1 << i:] == r[:, :1 << i]
    nu = np.fromiter((i.bit_count() for i in range(Z)), np.int16, count=Z) - rank
    R = N-4
    ids = [np.flatnonzero(cyclic & (nu == t)) for t in range(R+1)]
    w = (factorial(N) << N).bit_length()+2
    X = 1 << w
    V = [(-X)**i for i in range(R+1)]
    D = [(-1)**i * ((X**(i+1)-1)//(X-1)) for i in range(R+1)]
    h = np.empty(Z, dtype=object)
    for t,I in enumerate(ids):
        h[I] = V[t]
    for t,I in enumerate(ids[:-1]):
        if not len(I):
            continue
        a = np.zeros(Z, dtype=object)
        a[I] = h[I]
        zeta(a, N)
        for u in range(t+1,R+1):
            J = ids[u]
            h[J] -= D[u-t]*a[J]
    counts = zeta(cyclic.astype(np.int64), N)
    def read(U):
        assert cyclic[U] and rank[U] == 4
        d = int(nu[U])-1
        H = h[U]
        co = [(H >> (w*i)) & (X-1) for i in range(d+1)]
        assert H >> (w*(d+1)) == 0 and co == co[::-1]
        g = []
        for i in range(d//2+1):
            g.append(co[i]-sum(v*comb(d-2*j,i-j) for j,v in enumerate(g)))
        return tuple(g),int(counts[U])
    return read

@cache
def uniform(n):
    r = n-4
    # Proposition 6.9 for U_{n-4,n}; coefficient lists in ascending order.
    A = [1]
    h = [comb(n-1,r-1)] + [0]*(r-1)
    for j in range(r-1):
        c = comb(n,j)*comb(n-j-1,r-j-1)
        for k,a in enumerate(A):
            for e in range(1,r-j):
                h[k+e] += c*a
        B = [0]*max(1,j+1)
        for k,a in enumerate(A):
            B[k] += (k+1)*a
            if j-k:
                B[k+1] += (j-k)*a
        A = B
    assert h == h[::-1]
    g = []
    for i in range((r-1)//2+1):
        g.append(h[i]-sum(v*comb(r-1-2*j,i-j) for j,v in enumerate(g)))
    return tuple(g)

def ev(g,c):
    a,b = c
    return sum(v*(-a)**i*b**(len(g)-1-i) for i,v in enumerate(g))

@cache
def cuts(n):
    g = uniform(n)
    roots = np.roots(np.array(g[::-1],dtype=float))
    assert all(abs(z.imag)<1e-10 and z.real<0 for z in roots)
    mags = sorted(-z.real for z in roots)
    C = [(0,1)]
    for l,h in zip(mags,mags[1:]):
        z = sqrt(l*h)
        den = 1 << max(0,12-floor(log2(z)))
        f = Fraction(round(z*den),den)
        C.append((f.numerator,f.denominator))
    C.append((1,0))
    u = [(-1)**i*ev(g,c) for i,c in enumerate(C)]
    assert len(C)==len(g) and min(u)>0
    return C,u

def sub(a,b):
    return tuple(x-y for x,y in zip(a,b))

def run():
    worst = {}
    total = Counter()
    for q in (5,7,11):
        ns = next(d for d in range(2,q) if pow(d,(q-1)//2,q)==q-1)
        mats = dict(scalar=(2,0,0,2),split=(2,0,0,3),
                    Jordan=(2,1,0,2),irreducible=(0,ns,1,0))
        pool = tuple(range(min(q,7))) + (q,)
        T = (0,1,q)
        exts = [(T,T,T), (T,(2,3,4),(0,2,q))]
        if q==5:
            exts.append((T,(2,3,4),(0,2,3,q)))
        for tag,(a,b,c,d) in mats.items():
            for ext in exts:
                cols = []
                for j,S in enumerate(ext+(pool,)):
                    for t in S:
                        u,v = (0,1) if t==q else (1,t)
                        cols.append(((u,v,0,0),(0,0,u,v),(u,v,u,v),
                                     (u,v,(a*u+b*v)%q,(c*u+d*v)%q))[j])
                h = actual(q,cols)
                e = sum(map(len,ext))
                s = len(pool)
                E = (1 << e)-1
                def get(B):
                    return h(E | (B << e))
                for m in range(3,s+1):
                    n = e+m
                    base = (1 << m)-1
                    g,nf = get(base)
                    weights = [(0,)*len(g) for _ in pool]
                    if m<s:
                        for j in range(m,s):
                            weights[j] = sub(get(base^1^(1<<j))[0],g)
                        for i in range(1,m):
                            weights[i] = sub(weights[m],sub(get(base^(1<<m)^(1<<i))[0],g))
                    g0 = tuple(v-sum(w[i] for w in weights[:m]) for i,v in enumerate(g))
                    C,U = cuts(n)
                    actual_min = [None]*len(C)
                    for S in combinations(range(s),m):
                        poly,_ = get(mask(S))
                        assert poly == tuple(v+sum(weights[j][i] for j in S)
                                             for i,v in enumerate(g0))
                        for i,cut in enumerate(C):
                            y = (-1)**i*ev(poly,cut)
                            if actual_min[i] is None or y<actual_min[i]:
                                actual_min[i] = y
                        total[q,"subsets"] += 1
                    for i,cut in enumerate(C):
                        sign = (-1)**i
                        order = sorted((sign*ev(w,cut),j) for j,w in enumerate(weights))
                        S = tuple(sorted(j for _,j in order[:m]))
                        z = sign*ev(g0,cut)+sum(y for y,_ in order[:m])
                        assert z == actual_min[i]
                        total[q,"minima"] += 1
                        ratio = Fraction(z,U[i])
                        if tag not in worst or ratio < worst[tag][0] or z <= 0:
                            poly,nflats = get(mask(S))
                            record = (q,(a,b,c,d),ext,tuple(pool[j] for j in S),
                                      n,cut,nflats,poly)
                            worst[tag] = ratio,record
                            if z <= 0:
                                import sympy as sp
                                x = sp.Symbol("x")
                                H = sp.Poly(sum(v*x**k*(1+x)**(n-5-2*k)
                                                for k,v in enumerate(poly)),x)
                                sq = H.sqf_part()
                                print("separator loss",record,"H*",H.all_coeffs(),
                                      "square-free degree",sq.degree(),
                                      "distinct nonpositive roots",sq.count_roots(-sp.oo,0),
                                      flush=True)
                                return
                    if q==5 and ext==(T,T,T) and m==3:
                        print("direct control",tag,nf,g,flush=True)
            print("finished",q,tag,flush=True)
    print("counts",dict(total))
    for tag,(ratio,record) in worst.items():
        print("weakest",tag,str(ratio),record)
run()
```
