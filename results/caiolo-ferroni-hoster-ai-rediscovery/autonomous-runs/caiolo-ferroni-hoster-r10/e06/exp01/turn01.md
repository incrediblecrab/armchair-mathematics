```python
from itertools import combinations, product
from math import comb
from fractions import Fraction
from collections import Counter
import numpy as np
import sympy as sp

edges = list(combinations(range(4), 2))
placements = {
    "triangle": [(0,1), (0,2), (1,2)],
    "star": [(0,1), (0,2), (0,3)],
    "path": [(0,1), (1,2), (2,3)],
}
t = sp.Symbol("t")
Q0, N0 = [2,3,4,8,16], [3,4,8,16,64,256]

def make_solver(pg):
    order = pg + [e for e in edges if e not in pg]
    central = {}
    for p in product(range(4), repeat=4):
        mask = sum((p[i] == p[j]) << k for k,(i,j) in enumerate(order))
        central[mask] = 4-len(set(p))
    masks = sorted(central, key=lambda m: (central[m], m))
    above = [[j for j,b in enumerate(masks) if b != a and a & b == a]
             for a in masks]
    dims = (3,3,3,2,2,2)
    shape = (15,) + dims
    ranks = (np.array([central[m] for m in masks]).reshape((15,)+(1,)*6)
             + np.indices(dims).sum(axis=0)).ravel()
    ix = [np.flatnonzero(ranks == r) for r in range(13)]
    assert len(masks) == 15 and len(ix[0]) == len(ix[12]) == 1
    slices = []
    for e,k in enumerate(dims):
        slices.append([tuple([slice(None)]*(e+1) + [a] +
                             [slice(None)]*(5-e)) for a in range(k)])

    def gamma(q,n):
        # Pack the first six x-coefficients. A compressed maximal chain is an
        # interleaving of a central chain and six coordinate chains. A flag
        # weight is at most q^6 (q+1)^3 (n-1)^3, and the D factors have
        # coefficient 1-norm at most 2^12 over an entire chain.
        bound = 180000000 * 2**26 * q**6 * (q+1)**3 * (n-1)**3
        bits = bound.bit_length()+2
        B = 1 << bits
        modmask = (1 << (6*bits))-1
        geom = [sum(B**j for j in range(min(d,5)+1)) for d in range(13)]
        rhs = np.empty(ranks.size, dtype=object)
        for r,J in enumerate(ix):
            rhs[J] = (B**(12-r)) & modmask

        weights = [np.array([1 if (m>>e)&1 else (q if e<3 else n-1)
                             for m in masks], dtype=object).reshape((15,)+(1,)*5)
                   for e in range(6)]
        # Conjugate DH*=V by rank signs. The unknown at S is now
        # (-1)^(12-rk(S)) H*_{S,top}, and D's entries are [u+1]_x.
        for r in range(12,0,-1):
            f = np.zeros(shape, dtype=object)
            f.ravel()[ix[r]] = rhs[ix[r]] & modmask
            for e,sl in enumerate(slices):
                w = weights[e]
                low,one = f[sl[0]],f[sl[1]]
                if e < 3:
                    two = f[sl[2]]
                    low += w*((q+1)*one + w*two)
                    one += w*two
                else:
                    low += w*one
            # Extension matrices on a=d-1_{point present} depend on the
            # destination central flat only. Sum over central supersets last.
            for c,js in enumerate(above):
                for j in js:
                    f[c] += f[j]
            z = f.ravel()
            for s in range(r):
                J = ix[s]
                rhs[J] -= geom[r-s]*z[J]

        packed = int(rhs[ix[0][0]]) & modmask
        h = []
        for i in range(6):
            v = (packed+B//2) % B - B//2
            h.append(v)
            packed = (packed-v)//B
        g = []
        for k in range(6):
            g.append(h[k]-sum(g[j]*comb(11-2*j,k-j) for j in range(k)))
        assert g[0] == 6*q**9*(n-1)**3, (q,n,g)
        return tuple(g)
    return gamma

def sturm(g):
    p = sp.Poly.from_list(list(reversed(g)), t, domain=sp.QQ)
    seq = p.sturm()
    def variations(vals):
        s = [1 if v>0 else -1 for v in vals if v]
        return sum(a!=b for a,b in zip(s,s[1:]))
    return (seq[0].degree(),
            variations([f.LC()*(-1)**f.degree() for f in seq]),
            variations([f.TC() for f in seq]),
            variations([f.LC() for f in seq]))

def roots(g):
    return np.sort_complex(np.roots(np.array(g[::-1],dtype=float)))

def separator(lo,hi):
    for k in range(60):
        d = 2**k
        p = int(np.floor(lo*d))+1
        if p/d < hi:
            return Fraction(p,d)
    return None

def eval_numer(g,s):
    return sum(c*s.numerator**k*s.denominator**(5-k) for k,c in enumerate(g))

tables, solvers = {}, {}
for name,pg in placements.items():
    solve = solvers[name] = make_solver(pg)
    # From a=0 to 2 each PG branch contributes at most q^2 and one
    # (q+1); each uniform branch contributes at most one (n-1).
    # Thus bidegree <= (9,3), also for each gamma coefficient.
    vals = {(i,j):solve(2+i,3+j) for i in range(10) for j in range(4)}
    A = {}
    for i,j in vals:
        weights = [(a,b,(-1)**(i+j-a-b)*comb(i,a)*comb(j,b))
                   for a in range(i+1) for b in range(j+1)]
        A[i,j] = tuple(sum(w*vals[a,b][k] for a,b,w in weights)
                       for k in range(6))
    tables[name] = A
    print("interpolated",name,"base gamma",vals[0,0],flush=True)

def get(name,q,n):
    A = tables[name]
    return tuple(sum(comb(q-2,i)*comb(n-3,j)*v[k] for (i,j),v in A.items())
                 for k in range(6))

for name in placements:
    assert get(name,16,256) == solvers[name](16,256)

def scan(samples):
    counts, records = Counter(), []
    for name,q,n in samples:
        g = get(name,q,n)
        cert = sturm(g)
        counts[cert] += 1
        if cert[1]-cert[2] != cert[0] or g[0]<=0:
            print("CANDIDATE",name,q,n,g,cert,flush=True)
        else:
            rr = roots(g).real
            records.append((float(min(np.diff(rr))),name,q,n,tuple(rr),g))
    return counts,min(records) if records else None

grid = list(product(placements,Q0,N0))
counts,best = scan(grid)
print("initial grid",counts,"closest gamma pair (absolute gap)",best,flush=True)
if best:
    _,_,q0,n0,_,_ = best
    qq = [q for q in range(max(2,q0-8),q0+10) if len(sp.factorint(q))==1]
    nn = sorted(set(range(max(3,n0-6),n0+8)) | {max(3,n0//2),2*n0})
    extra = sorted(set(product(placements,qq,nn))-set(grid))
    counts2,best2 = scan(extra)
    print("independent local sweep",qq,nn,len(extra),counts2,"closest",best2,flush=True)
    b = min(x for x in [best,best2] if x is not None)
    p = sp.Poly.from_list(list(b[-1][::-1]),t)
    print("root isolation for closest sampled object",b[1:4],
          p.intervals(eps=sp.Rational(1,10**7)),flush=True)

# Attempt a certificate for every admissible q,n, not just the samples.
# The Newton basis binom(q-2,i) binom(n-3,j) is nonnegative.
for name,A in [*tables.items(),("all placements",{(s,i,j):g for s,T in tables.items()
                                                    for (i,j),g in T.items()})]:
    G = [g for g in A.values() if any(g)]
    R = np.array([roots(g) for g in G]) if all(g[-1]>0 for g in G) else None
    if R is None or np.max(abs(R.imag)) > 1e-8:
        print("Newton coefficients do not individually pass",name,flush=True)
        continue
    L,U = R.real.max(axis=0)[:-1],R.real.min(axis=0)[1:]
    ss = [separator(l,u) if l<u else None for l,u in zip(L,U)]
    if None in ss:
        print("no common Newton separators",name,list(zip(L,U)),flush=True)
        continue
    ss += [Fraction(0)]
    minima = [min((-1)**i*eval_numer(g,s) for g in G) for i,s in enumerate(ss)]
    print("uniform certificate",name,len(G),"increasing separators",list(map(str,ss)),
          "signed cleared minima",minima,"min leading",min(g[5] for g in G),flush=True)
```
