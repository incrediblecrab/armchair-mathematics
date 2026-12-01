```python
from math import comb, frexp, ldexp, sqrt
from functools import cache
from itertools import accumulate
import numpy as np

R, N = 32, 64

def rep(p, k):
    out = [0] * (len(p) + k)
    for i, a in enumerate(p):
        for j in range(k + 1):
            out[i+j] += a
    return out

def gamma(p):
    p = p[:]
    m = len(p) - 1
    g = []
    for i in range(m//2 + 1):
        a = p[i]
        g.append(a)
        for j in range(m - 2*i + 1):
            p[i+j] -= a * comb(m-2*i, j)
    assert not any(p)
    return tuple(g)

# F_j is the bottom-to-top entry of A^{-1} on the Boolean lattice.
F = [[1]]
for k in range(1, R):
    f = [0]*(k+1)
    for j in range(k):
        a = (-1)**(k-j+1) * comb(k, j)
        for i, v in enumerate(rep(F[j], k-j)):
            f[i] += a*v
    F.append(f)

@cache
def columns(r, hyper):
    s = r-1
    if hyper:
        # b_m: coefficient of binom(m,j), for j<s.
        return tuple(gamma([(-1)**(s-j+1)*v for v in rep(F[j], s-j)])
                     for j in range(s))
    # After eliminating the top entry of A^{-1}, the gap-d factor
    # in H* is (-x)^d - A_d = (-1)^(d+1) (1+...+x^(d-1)).
    return tuple(gamma([(-1)**(r-j+1)*v for v in rep(F[j], r-j-1)])
                 for j in range(r))

@cache
def poly(r, m, hyper):
    cols = columns(r, hyper)
    a = [sum(comb(m,j)*col[i] for j,col in enumerate(cols))
         for i in range(len(cols[0]))]
    if hyper:
        for i, v in enumerate(gamma(F[r-1])):
            a[i] -= comb(m, r-1)*v
    return tuple(a)

def add(a,b,k=1):
    return tuple(x+k*y for x,y in zip(a,b))

assert poly(3,4,False) == (3,5)
assert poly(3,3,True) == (-1,-1)

def root_magnitudes(g):
    roots = np.roots(np.array(g[::-1], dtype=float)/float(max(g)))
    if not all(abs(v.imag) < 1e-8*abs(v.real) and v.real < 0 for v in roots):
        return None
    return sorted(-float(v.real) for v in roots)

def dyadic(v):
    _, e = frexp(v)
    return float(ldexp(round(ldexp(v, 12-e)), e-12)).as_integer_ratio()

def propose(polys):
    roots = [root_magnitudes(g) for g in polys]
    if any(v is None for v in roots):
        return None
    out = []
    for i in range(len(roots[0])-1):
        lo, hi = max(v[i] for v in roots), min(v[i+1] for v in roots)
        if not lo < hi:
            return None
        out.append(dyadic(sqrt(lo*hi)))
    return tuple(out)

@cache
def weights(p,q,d):
    return tuple((-p)**j*q**(d-j) for j in range(d+1))

def cert(g, probes):
    if probes is None or min(g[0],g[-1]) <= 0 or len(probes) != len(g)-2:
        return False
    if any(p*s >= q*r for (p,q),(r,s) in zip(probes,probes[1:])):
        return False
    for i,(p,q) in enumerate(probes, 1):
        v = sum(x*y for x,y in zip(g,weights(p,q,len(g)-1)))
        if (-1)**i*v <= 0:
            return False
    return True

# All prefix subset-sum distributions, modulo the full ground-set size.
def prefixes(n):
    kmax = min(n,R)
    rows = [(1,)+(0,)*(n-1)] + [(0,)*n]*kmax
    pre = [tuple(rows)]
    for e in range(n):
        for k in range(min(e+1,kmax),0,-1):
            a = rows[k-1]
            rot = a[-e:]+a[:-e] if e else a
            rows[k] = tuple(x+y for x,y in zip(rows[k],rot))
        pre.append(tuple(rows))
    return pre

cached_probes = {}
stats = {r:[0,0,0,0] for r in range(9,R+1)}
unresolved = []
sample = None
largest = (0,None)
for n in range(10,N+1):
    pre = prefixes(n)
    for r in range(9,min(R,n-1)+1):
        U, D = poly(r,n,False), poly(r,r,True)
        total = pre[n][r]
        for h in range(r,n):
            row = pre[h][r-1]
            ps = list(accumulate(row+row, initial=0))
            counts = [total[s]-pre[h][r][s]-(ps[s+n-h+1]-ps[s+1])
                      for s in range(n)]
            assert min(counts) >= 0 and sum(counts) == comb(n,r)-comb(h,r)-(n-h)*comb(h,r-1)
            C = max(counts)
            residue = counts.index(C)
            M = add(U,poly(r,h,True))
            corners = (U,add(U,D,C),M,add(M,D,C))
            st = stats[r]
            st[0] += 1
            st[1] += C+1
            P = cached_probes.get(r)
            if not all(cert(g,P) for g in corners):
                P = propose(corners)
                if all(cert(g,P) for g in corners):
                    cached_probes[r] = P
                    st[2] += 1
                else:
                    for name, pair in [('control',corners[:2]),('mixed',corners[2:])]:
                        Q = propose(pair)
                        if not all(cert(g,Q) for g in pair):
                            unresolved.append((r,n,h,C,residue,name,pair))
                    st[3] += 1
            if C > largest[0]:
                largest = (C,(r,n,h,residue))
            if (r,n,h) == (9,18,12):
                sample = (r,n,h,C,residue,corners[2:],P)
print("r : [segments, integer counts including zero, new four-corner separators, four-corner misses]")
for r,st in stats.items():
    print(r,st)
print("totals",list(map(sum,zip(*stats.values()))))
print("largest C and (r,n,h,residue)",largest)
print("sample (r,n,h,C,residue,(G0,GC),positive magnitudes of negative separators)",sample)
print("unresolved endpoint pairs",len(unresolved))
for v in unresolved[:4]:
    print(v)
```
