```python
from itertools import product
from math import comb
from fractions import Fraction
import sympy as sp

t = sp.symbols("t")

def factor(r, p, omit, fano=False):
    # With one omitted basis, relabel it as the first block.
    blocks = (1,) * 7 if fano else ((r, p-r) if omit else (p,))
    E = tuple(blocks)
    profiles = list(product(*(range(n+1) for n in blocks)))
    rank = {}
    for u in profiles:
        if fano:
            span = {0}
            for i, bit in enumerate(u, 1):
                if bit:
                    span |= {z ^ i for z in span}
            rank[u] = len(span).bit_length()-1
        else:
            rank[u] = min(r, sum(u)) - int(omit and u == (r, 0))
    flat = {}
    for u in profiles:
        flat[u] = all(rank[u[:i]+(k+1,)+u[i+1:]] > rank[u]
                      for i, k in enumerate(u) if k < E[i])
    lower = {}
    for v in profiles:
        row = []
        for u in product(*(range(k+1) for k in v)):
            n = 1
            for k, j in zip(v, u):
                n *= comb(k, j)
            row.append((u, n))
        lower[v] = row
    return E, rank, flat, lower

def gamma(a, p, b, q, i, j, fano=False):
    A, ra, fa, la = factor(a, p, i)
    B, rb, fb, lb = factor(b, q, j, fano)
    ranks = {}
    for u in ra:
        for v in rb:
            if u == A:
                if fb[v]:
                    ranks[u,v] = a + rb[v]
            elif fa[u] and sum(v)-rb[v] < a-ra[u]:
                ranks[u,v] = ra[u] + sum(v)
    R = a+b
    flags, aug = {}, {}
    # K=(x*(zeta^rev)^sgn-zeta^sgn)/(x-1).
    # From the defining inverse, H*=K^{-1}*(zeta^rev)^sgn.
    # Check at R distinct integers, enough for degree <= R-1.
    xs = list(range(R))
    K = [[(-1)**h * sum(x**k for k in range(h+1)) for x in xs]
         for h in range(R+1)]
    for V in sorted(ranks, key=ranks.get):
        k = ranks[V]
        if not k:
            flags[V], aug[V] = [1], [1]*R
            continue
        row = [1]+[0]*((1 << (k-1))-1)
        F = [0]*R
        H = [0]*R if k == R else None
        for u, nu in la[V[0]]:
            for v, nv in lb[V[1]]:
                W = u,v
                if W == V or W not in ranks:
                    continue
                h = ranks[W]
                n = nu*nv
                if h:
                    offset = 1 << (h-1)
                    for z, val in enumerate(flags[W]):
                        row[offset+z] += n*val
                d = k-h
                for z, val in enumerate(aug[W]):
                    F[z] -= n*val*K[d][z]
                    if H is not None:
                        H[z] += n*val*(-xs[z])**d
        flags[V], aug[V] = row, F
        if H is not None:
            H = [s+v for s,v in zip(H,F)]
    beta = flags[A,B].copy()
    for bit in (1 << k for k in range(R-1)):
        for mask in range(len(beta)):
            if mask & bit:
                beta[mask] -= beta[mask ^ bit]
    G = [0]*((R-1)//2+1)
    for S in range(1 << (R-2)):
        if not S & (S << 1):
            G[S.bit_count()] += beta[(len(beta)-1) ^ S]
    for x, val in zip(xs,H):
        assert val == sum(c*x**k*(1+x)**(R-1-2*k) for k,c in enumerate(G))
    return G

def add(*terms):
    return [sum(n*c for (n,_),c in zip(terms,col)) for col in zip(*(g for _,g in terms))]

def ev(g, x):
    # Positive-denominator clearing.
    return sum(c*x.numerator**k*x.denominator**(len(g)-1-k) for k,c in enumerate(g))

def separators(corners):
    d = len(corners[0])-1
    brackets = []
    for g in corners:
        P = sp.Poly.from_list(g[::-1], t)
        iv = P.intervals(eps=sp.Rational(1, 10**12))
        if len(iv) != d or any(m != 1 or hi >= 0 for (lo,hi),m in iv):
            return None
        brackets.append([(Fraction(lo),Fraction(hi)) for (lo,hi),m in iv])
    cuts = []
    for k in range(d-1):
        lo = max(row[k][1] for row in brackets)
        hi = min(row[k+1][0] for row in brackets)
        if lo >= hi:
            return None
        for den in range(1,10001):
            z = Fraction((lo*den).__floor__()+1,den)
            if z < hi:
                break
        else:
            z = (lo+hi)/2
        cuts.append(z)
    margins = [min(g[-1] for g in corners)]
    for k,x in enumerate(cuts,1):
        margins.append(min((-1)**(d-k)*ev(g,x) for g in corners))
    margins.append(min(g[0] for g in corners))
    assert min(margins) > 0
    return list(map(str,cuts)), margins

for a,p,b,q,fano in [(4,11,5,11,False), (5,11,6,13,False),
                      (5,13,6,13,False), (6,11,3,7,True)]:
    M, N = comb(p,a)//p, 0 if fano else comb(q,b)//q
    print("family", (a,p,b,q), "Fano" if fano else "", "bounds", M,N,flush=True)
    base = gamma(a,p,b,q,0,0,fano)
    L = add((1,gamma(a,p,b,q,1,0,fano)),(-1,base))
    Z = [0]*len(base)
    if fano:
        B = D = Z
    else:
        B = add((1,gamma(a,p,b,q,0,1)),(-1,base))
        D = add((1,gamma(a,p,b,q,1,1)),(-1,base),(-1,L),(-1,B))
        assert D[0] == 1, D
    def at(m,n):
        return add((1,base),(m,L),(n,B),(m*n,D))
    corners = [at(m,n) for m in (0,M) for n in sorted({0,N})]
    print("G00, deltaL, deltaR, mixed:", base,L,B,D)
    cert = separators(corners)
    print("common cuts and minimum oriented integer values (-infty,cuts,0):",cert,flush=True)
    if cert is None:
        failures = []
        for m in range(M+1):
            for n in range(N+1):
                g = at(m,n)
                P = sp.Poly.from_list(g[::-1],t).sqf_part()
                if P.count_roots(-sp.oo,0) != P.degree():
                    failures.append((m,n,g,P.intervals()))
                    break
            if failures:
                break
        print("Sturm fallback, first failure:",failures,flush=True)
```
