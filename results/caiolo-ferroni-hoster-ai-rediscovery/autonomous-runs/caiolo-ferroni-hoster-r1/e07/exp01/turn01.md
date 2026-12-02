```python
from itertools import product, combinations
from math import comb, prod, isfinite
from fractions import Fraction
from random import Random
from time import monotonic
import numpy as np
import sympy as sp

rng = Random(730409)
bits = (1, 2, 4, 8)
masks = range(16)
sub = [[j for j in masks if j & m == j] for m in masks]
V = tuple(0 if not m else 2 if m.bit_count() == 1 else
          3 if m.bit_count() == 2 and m != 12 else 4 for m in masks)
seed = tuple(2*z + int(m != 0) for m, z in enumerate(V))
edges = [(s, s|i) for s in masks for i in bits if not s&i]
squares = [(s, s|i, s|j, s|i|j) for s in masks
           for i, j in combinations(bits, 2) if not s&(i|j)]

def gap(f):
    return sum(f[i] for i in (1, 2, 12, 7, 11)) - sum(f[i] for i in (3, 5, 9, 6, 10))

def valid(f):
    return (f[0] == 0 and gap(f) > 0 and
            all(f[s] <= f[t] for s,t in edges) and
            all(f[a]+f[b] >= f[s]+f[t] for s,a,b,t in squares))

def witnesses(f):
    out = []
    for k in bits:
        rest = [i for i in bits if i != k]
        if min(f[k|i] for i in rest) == f[k]:
            continue
        pairs = tuple(i|j for i,j in combinations(rest, 2)
                      if f[k|i|j] < f[15] and f[k|i|j]+f[k] < f[k|i]+f[k|j])
        if len(pairs) >= 2:
            out.append((k, pairs))
    return out

def profile(a, increments):
    return tuple(a*V[m]+sum(bool(s&m) for s in increments) for m in masks)

def profiles(r):
    a = (r-4)//4
    directed = profile(a, [6, 10, 4, 8]+[15]*(r-4*a-4))
    assert valid(directed) and witnesses(directed)
    base = profile(r//4, [15]*(r%4))
    keep = [base, directed]
    if r == 9:
        assert base == seed
        for m in range(1,15):
            for d in (-1,1):
                g = list(seed); g[m] += d
                if valid(g):
                    keep.append(tuple(g))
    pool = set()
    for trial in range(100):
        a = rng.randint(1,r//4)
        f = profile(a, [rng.randrange(1,16) for _ in range(r-4*a)])
        if not valid(f):
            f = directed
        for _ in range(60):
            m = rng.randrange(1,15)
            g = list(f); g[m] += rng.choice((-1,1))
            if valid(g):
                f = tuple(g)
        pool.add(f)
    pool = sorted(pool)
    rng.shuffle(pool)
    pool.sort(key=lambda f: (-len(witnesses(f)), -len(set(f[i] for i in (7,11,13,14)))))
    return list(dict.fromkeys(keep + pool[:6] + pool[-2:]))

# A flat with full blocks K inside I has partial occupancies t on I\K.
# Every nonempty J in I\K needs t(J)<f(K|J)-f(K). Its restriction
# splits as M_K plus |t| coloops because its rank is f(K)+|t|.
def geometry(f):
    geom = [[] for _ in masks]
    for I in masks:
        for K in sub[I][:-1]:
            D = I^K
            inds = [i for i,b in enumerate(bits) if b&D]
            shape = tuple(f[K|bits[i]]-f[K] for i in inds)
            if min(shape) == 0:
                continue
            c = np.indices(shape, dtype=np.int16).reshape(len(inds),-1)
            ok = np.ones(c.shape[1], dtype=bool)
            for J in sub[D]:
                if J.bit_count() >= 2:
                    ok &= c[[j for j,i in enumerate(inds) if J&bits[i]]].sum(axis=0) < f[K|J]-f[K]
            c = c[:,ok]
            if c.shape[1]:
                geom[I].append((K, inds, c, c.sum(axis=0)))
    return geom

def gamma(f, n, geom):
    r = f[15]
    tab = [np.array([comb(n[i],j) for j in range(f[b]+1)], dtype=object)
           for i,b in enumerate(bits)]
    # Pack gamma coefficients by evaluating at B. By Theorem 4.9 each
    # coefficient counts maximal chains, of which there are at most |E|^r.
    shift = 1+r*sum(n).bit_length()
    B = 1 << shift
    u = [1,1]
    for d in range(2,r+1):
        u.append(u[-1]-B*u[-2])
    Q = {}
    for I in masks:
        lo = []
        for K, inds, c, deg in geom[I]:
            w = np.ones(len(deg), dtype=object)
            for i, row in zip(inds,c):
                w *= tab[i][row]
            totals = np.zeros(int(deg.max())+1,dtype=object)
            np.add.at(totals,deg,w)
            lo.extend((K,k,int(z)) for k,z in enumerate(totals) if z)
        for j in range(r-f[I]+1):
            h = f[I]+j
            if h == 0:
                Q[I,j] = 1
                continue
            layers = [0]*(h+1)
            for K,k,z in lo:
                for v in range(j+1):
                    layers[h-f[K]-k-v] += z*comb(j,v)*Q[K,k+v]
            for v in range(j):
                layers[j-v] += comb(j,v)*Q[I,v]
            assert layers[0] == 0
            if I == 15:
                # Eliminate the top in H*=A^{-1}Z(-x): the last
                # interval contributes (-1)^(d+1) u_{d-1} in gamma form.
                a = sum((-1)**(d+1)*u[d-1]*layers[d] for d in range(1,h+1))
                assert a > 0
                g = []
                for _ in range((r-1)//2+1):
                    g.append(a % B); a >>= shift
                assert not a and min(g) > 0
                return tuple(g)
            Q[I,j] = sum((-1)**(d+1)*u[d]*layers[d] for d in range(1,h+1))

def expand(g,r):
    h = [0]*r
    for j,z in enumerate(g):
        for k in range(r-2*j):
            h[k+j] += z*comb(r-1-2*j,k)
    return tuple(h)

def direct_seed(f,n,h):
    # Independent check: enumerate the full occupancy box using the min-rank
    # oracle, then solve the upper recurrence as polynomials packed at X.
    ss = list(product(*(range(z+1) for z in n)))
    ranks = {s:min(f[m]+sum(s[i] for i,b in enumerate(bits) if not b&m)
                   for m in masks) for s in ss}
    flats = [s for s in ss if all(s[i]==n[i] or
             ranks[s[:i]+(s[i]+1,)+s[i+1:]] > ranks[s] for i in range(4))]
    X = 1 << (2+f[15]*(sum(n).bit_length()+1))
    A = [(-1)**d * sum(X**j for j in range(d+1)) for d in range(f[15]+1)]
    P = {}
    for s in sorted(flats,key=ranks.get,reverse=True):
        p = (-X)**(f[15]-ranks[s])
        for t,pt in P.items():
            if all(a <= b for a,b in zip(s,t)):
                N = prod(comb(n[i]-s[i],t[i]-s[i]) for i in range(4))
                p -= N*A[ranks[t]-ranks[s]]*pt
        P[s] = p
    assert P[(0,)*4] == sum(z*X**i for i,z in enumerate(h))
    return [sum(ranks[s]==k for s in flats) for k in range(f[15]+1)]

def sign_at_minus(g,q):
    a,b = -q.numerator,q.denominator
    v = sum(z*a**i*b**(len(g)-1-i) for i,z in enumerate(g))
    return (v>0)-(v<0)

def separators(left,right):
    out = []
    for l,h in zip(left,right):
        if not (0 < l < h):
            return None
        for k in range(100):
            den = 1 << k
            p = int(l*den)+1
            if p/den < h:
                out.append(Fraction(p,den))
                break
        else:
            return None
    return tuple(out)

def passes(g,sep):
    return sep is not None and len(sep)==len(g)-2 and all(
        sign_at_minus(g,z)==(-1)**i for i,z in enumerate(sep,1))

x = sp.Symbol('x')
def sturm(h):
    H = sp.Poly.from_list(list(reversed(h)),x,domain=sp.QQ)
    cert = []
    for p,m in H.sqf_list()[1]:
        assert p.eval(0) != 0
        chain = p.sturm()
        def var(vals):
            v = [int(sp.sign(z)) for z in vals if z]
            return sum(a!=b for a,b in zip(v,v[1:]))
        L = var([(-1)**q.degree()*q.LC() for q in chain])
        R = var([q.eval(0) for q in chain])
        cert.append((p.degree(),m,L,R))
    return cert, sum(m*(L-R) for d,m,L,R in cert)

start = monotonic()
for r in range(9,19):
    fs = profiles(r)
    samples = []
    for f in fs:
        assert valid(f) and f[15]==r
        geo = geometry(f)
        caps = tuple(f[b] for b in bits)
        for delta in [(0,0,0,0),(1,2,3,4),(31,31,31,31),
                      (0,1,127,65535),(65535,127,1,0),(4096,0,4096,0)]:
            n = tuple(z+d for z,d in zip(caps,delta))
            g = gamma(f,n,geo)
            roots = np.roots(np.array(g[::-1],dtype=float)/max(g))
            roots = sorted(-float(z.real) for z in roots if isfinite(z.real) and z.real<0)
            sep = separators(roots[:-1],roots[1:]) if len(roots)==len(g)-1 else None
            if not passes(g,sep):
                h = expand(g,r)
                cert,count = sturm(h)
                if count < r-1:
                    print("COUNTEREXAMPLE mask order 0..15",f,n,"G",g,"H",h,
                          "Sturm (factor degree,multiplicity,V(-inf),V(0))",cert,flush=True)
                    raise SystemExit
            if f==seed and n==caps:
                h = expand(g,r)
                print("SEED",n,"flat orbit counts",direct_seed(f,n,h),
                      "G",g,"H",h,"Sturm",sturm(h),flush=True)
            samples.append((f,n,g,roots))
    common = None
    if all(len(z)==(r-1)//2 for _,_,_,z in samples):
        left = np.max([z[:-1] for _,_,_,z in samples],axis=0)
        right = np.min([z[1:] for _,_,_,z in samples],axis=0)
        common = separators(left,right)
    common_ok = sum(passes(g,common) for _,_,g,_ in samples)
    print("rank",r,"profiles",len(fs),"with whole-block overlap",sum(bool(witnesses(f)) for f in fs),
          "cases",len(samples),"common separator magnitudes",
          None if common is None else list(map(str,common)),"certified by common",common_ok,
          "elapsed",round(monotonic()-start,1),flush=True)
    eligible = [s for s in samples if witnesses(s[0]) and len(s[3])==len(s[2])-1]
    if eligible:
        def score(s):
            return min(b/a for a,b in zip(s[3],s[3][1:]))
        s = min(eligible,key=score)
        print("minimum adjacent magnitude ratio among overlap cases",round(score(s),6),flush=True)
        if r in (9,18):
            f,n,g,z = s
            print("OVERLAP EXAMPLE f[0..15]",f,"n",n,"gap",gap(f),"witness masks",witnesses(f),
                  "G",g,"H Sturm",sturm(expand(g,r)),flush=True)
```
