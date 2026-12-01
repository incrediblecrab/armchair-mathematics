```python
from collections import Counter
from fractions import Fraction
from functools import cache
from math import comb
import sympy as sp

t = sp.Symbol("t")

def flags(r, nodes, rank, inside, top):
    # inside(L,F) counts lower flats of type L in one fixed flat of type F.
    lower = {(F,j): [(L,c) for L in nodes if rank(L) == j and (c := inside(L,F))]
             for F in nodes for j in range(1, rank(F))}
    @cache
    def chains(F, mask):
        if not mask:
            return 1
        j = mask.bit_length()
        rest = mask ^ (1 << (j-1))
        return sum(c * chains(L, rest) for L,c in lower[F,j])
    return [chains(top, m) for m in range(1 << (r-1))]

def spike_flags(r):
    # P = partial transversal, Z = tip plus entire legs, H = odd transversal.
    nodes = [(a,i) for a in ("P","Z") for i in range(r-1)] + [("H",r-1),("E",r)]
    def rank(F):
        return F[1] + (F[0] == "Z")
    def inside(L,F):
        a,j = L
        b,i = F
        if b == "E":
            if a == "P": return comb(r,j) * 2**j
            if a == "Z": return comb(r,j)
            if a == "H": return 2**(r-1)
        if b == "Z":
            if a == "P": return comb(i,j) * 2**j
            if a == "Z": return comb(i,j)
        if b == "P" and a == "P": return comb(i,j)
        if b == "H" and a == "P": return comb(r,j)
        return 0
    return flags(r, nodes, rank, inside, ("E",r))

def uniform_flags(r,n):
    return flags(r, range(r+1), int, lambda j,i: comb(n if i == r else i,j), r)

def before_relaxation_flags(r):
    # U_{r-1,r} direct sum a coloop; the last uniform flat has size r.
    nodes = [(i,b) for i in range(r) for b in (0,1)]
    def size(i): return r if i == r-1 else i
    def inside(L,F):
        return comb(size(F[0]),size(L[0])) if L[1] <= F[1] else 0
    return flags(r, nodes, sum, inside, (r-1,1))

def gamma(r,f):
    h = f.copy()
    for i in range(r-1):
        bit = 1 << i
        for m in range(len(h)):
            if m & bit:
                h[m] -= h[m ^ bit]
    g = [0] * ((r-1)//2 + 1)
    for s in range(1 << (r-2)):
        if not s & (s << 1):
            g[s.bit_count()] += h[(len(h)-1) ^ s]
    return g

def expand_H(r,g):
    h = [0]*r
    for j,c in enumerate(g):
        for i in range(r-2*j):
            h[i+j] += c * comb(r-1-2*j,i)
    return h

def eulerian(r):
    a = [1]
    for n in range(2,r+1):
        a = [(i+1)*(a[i] if i < len(a) else 0)
             + (n-i)*(a[i-1] if i else 0) for i in range(n)]
    return a

def variations(values):
    signs = [1 if v > 0 else -1 for v in values if v != 0]
    return sum(a != b for a,b in zip(signs,signs[1:]))

def sturm(g):
    P = sp.Poly.from_list(g[::-1], t, domain=sp.QQ)
    Q = P.exquo(P.gcd(P.diff()))
    seq = Q.sturm()
    vm = variations([(-1)**p.degree() * p.LC() for p in seq])
    vz = variations([p.TC() for p in seq])
    return Q.degree(), vm, vz

def sign_at_minus(g,z):
    p,q = z.numerator,z.denominator
    v,scale = g[-1],1
    for c in reversed(g[:-1]):
        scale *= q
        v = -p*v + c*scale
    return (v > 0) - (v < 0)

def cuts(polys):
    # Find d-1 common alternating cuts between zero and negative infinity.
    d = len(polys[0])-1
    grid = {Fraction(p,q) for p in range(1,33) for q in range(1,65)}
    grid.update(Fraction(1,q) for q in range(1,4097))
    grid.update(Fraction(2)**i for i in range(-30,31))
    best = [(0,())] + [None]*(d-1)
    for z in sorted(grid):
        signs = {sign_at_minus(g,z) for g in polys}
        for j in range(d-1,0,-1):
            if signs == {(-1)**j} and best[j-1] is not None:
                cost,path = best[j-1]
                candidate = (cost+z.numerator+z.denominator, path+(-z,))
                if best[j] is None or candidate < best[j]:
                    best[j] = candidate
    return [str(a) for a in best[-1][1]] if best[-1] else None

assert gamma(3,uniform_flags(3,4)) == [3,5]
by_degree = {}
for r in range(7,13):
    base = gamma(r,spike_flags(r))
    unif, old = uniform_flags(r,r+1), before_relaxation_flags(r)
    df = [a-b for a,b in zip(unif,old)]
    high = 1 << (r-2)
    for m,change in enumerate(df):
        v = m & (high-1)
        j = v.bit_length()
        ways, n = 1,r
        while v:
            i = v.bit_length()
            ways *= comb(n,i)
            n = i
            v ^= 1 << (i-1)
        assert change == ((r-j-1)*ways if m & high else 0)
    inc = gamma(r,df)
    assert expand_H(r,inc) == eulerian(r)
    K = 1 << (r-1)
    endpoint = [a+K*b for a,b in zip(base,inc)]
    print("r =",r,"G0 ascending =",base,"D ascending =",inc,flush=True)
    stats, first_bad = Counter(), None
    for k in range(K+1):
        g = [a+k*b for a,b in zip(base,inc)]
        assert all(c > 0 for c in g)
        deg,vm,vz = sturm(g)
        stats[deg,vm,vz] += 1
        if vm-vz != deg and first_bad is None:
            first_bad = (k,g,expand_H(r,g),deg,vm,vz)
    print("  (squarefree degree,V(-inf),V(0)): multiplicity =",dict(stats),
          "first failure =",first_bad,flush=True)
    print("  common cuts for G0 and D:",cuts([base,inc]),
          "; for G0 and Gmax:",cuts([base,endpoint]),flush=True)
    by_degree.setdefault(len(base)-1,[]).extend([base,inc])
for d,polys in by_degree.items():
    print("joint cuts for both ranks of degree",d,"using G0 and D:",cuts(polys))
```
