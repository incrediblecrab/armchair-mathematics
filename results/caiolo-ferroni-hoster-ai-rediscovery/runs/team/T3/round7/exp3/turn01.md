```python
from itertools import combinations, product
from collections import Counter
from fractions import Fraction
from math import comb, gcd
import numpy as np
from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form

T = set("123 124 135 146 156 236 245 256 345 346".split())
perm = str.maketrans("1267", "2176")
U = {"".join(sorted(f.translate(perm))) for f in T}
C = sorted(T & U)
assert C == ["123", "124", "345"]
A, B = sorted(T-U), sorted(U-T)
bridges = ["167", "267", "367"]
E = A + B + bridges
n = len(E)
assert n == len(set(E)) == 17
edges = list(combinations("1234567", 2))

def column(f):
    i,j,k = f
    return tuple(int(e == (j,k)) - int(e == (i,k)) + int(e == (i,j))
                 for e in edges)

cols = {f: column(f) for f in C+E}
def mask(faces):
    return sum(1 << E.index(f) for f in faces)

def rank_table(binary):
    basis = {}
    if binary:
        vectors = {f: sum(1 << i for i,x in enumerate(v) if x & 1)
                   for f,v in cols.items()}
        def insert(v):
            while v:
                p = v.bit_length()-1
                if p not in basis:
                    basis[p] = v
                    return p
                v ^= basis[p]
            return None
    else:
        vectors = cols
        def insert(v):
            for p in range(len(v)):
                a = v[p]
                if not a:
                    continue
                if p not in basis:
                    g = gcd(*v)
                    basis[p] = tuple(x//g for x in v)
                    return p
                w = basis[p]
                h = gcd(w[p], a)
                u,z = w[p]//h, a//h
                v = tuple(u*x-z*y for x,y in zip(v,w))
            return None

    for f in C:
        assert insert(vectors[f]) is not None
    vs = [vectors[f] for f in E]
    out = np.empty(1 << n, dtype=np.int8)
    def visit(m,start):
        out[m] = len(basis)-len(C)
        for i in range(start,n):
            p = insert(vs[i])
            visit(m | (1 << i), i+1)
            if p is not None:
                del basis[p]
    visit(0,0)
    return out

R = {"F2":rank_table(True), "Q":rank_table(False)}
for field, tab in R.items():
    expected = 6 if field == "F2" else 7
    for private in [A,B]:
        assert tab[mask(private)] == expected
        assert all(tab[mask(set(private)-{f})] == 6 for f in private)
print("A,B:", A,B, "full ranks:", {f:int(v[-1]) for f,v in R.items()})
print("Q minus F2 rank, all 2^17 subsets after C:", sorted(Counter(map(int,R["Q"]-R["F2"])).items()))

rng = np.random.default_rng(73)
for m in [0,mask(A),mask(B),mask(A+B),(1<<n)-1,*map(int,rng.integers(1<<n,size=24))]:
    fs = C+[f for i,f in enumerate(E) if m >> i & 1]
    D = smith_normal_form(Matrix([cols[f] for f in fs]).T,domain=ZZ)
    diag = list(map(int,D.diagonal()))
    assert sum(x != 0 for x in diag)-3 == R["Q"][m]
    assert sum(x % 2 for x in diag)-3 == R["F2"][m]

def minor_indices(kept,contract):
    inds = np.array([mask(contract)],dtype=np.int32)
    for f in kept:
        inds = np.concatenate((inds,inds | mask([f])))
    return inds

def flag_counts(rho,h):
    # Every flat of rank <= h survives truncation to rank h+1.
    N = len(rho)
    flat = np.ones(N,dtype=bool)
    step = 1
    while step < N:
        rr = rho.reshape(-1,2*step)
        flat.reshape(-1,2*step)[:,:step] &= rr[:,:step] < rr[:,step:]
        step *= 2
    levels = [np.flatnonzero(flat & (rho == j)) for j in range(h+1)]
    assert len(levels[0]) == 1
    alpha = [0]*(1<<h)
    alpha[0] = 1
    def visit(pattern,last,subtotals):
        for j in range(last+1,h+1):
            ids = levels[j]
            vals = subtotals[ids]
            pat = pattern | (1<<(j-1))
            alpha[pat] = int(vals.sum())
            if j < h:
                # Subset zeta transform: sum the counts at all possible
                # preceding flats contained in each prospective next flat.
                a = np.zeros(N,dtype=np.int64)
                a[ids] = vals
                s = 1
                while s < N:
                    v = a.reshape(-1,2*s)
                    v[:,s:] += v[:,:s]
                    s *= 2
                visit(pat,j,a)
    # Each partial flag extends to an ordered independent tuple of length
    # at most 7, so even the intermediate sums fit comfortably in int64.
    visit(0,0,np.ones(N,dtype=np.int64))
    return alpha

def gamma(alpha,r):
    h = r-1
    full = (1<<h)-1
    beta = alpha[:full+1]
    for j in range(h):
        bit = 1<<j
        for m in range(1<<h):
            if m & bit:
                beta[m] -= beta[m^bit]
    assert min(beta) >= 0
    g = [0]*(h//2+1)
    for s in range(1<<(h-1)):
        if not (s & (s<<1)):
            g[s.bit_count()] += beta[full^s]
    return tuple(g)

def chow(g,r):
    d = r-1
    return tuple(sum(v*comb(d-2*j,k-j) for j,v in enumerate(g)
                     if j <= k <= d-j) for k in range(d+1))

def discriminant(g):
    a,b,c,d = g
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

def subsets(fs):
    for k in range(len(fs)+1):
        yield from combinations(fs,k)

cases = [(bs,()) for bs in subsets(bridges)]
cases += [(tuple(bridges),p) for p in product(A,B)
          if all(t[mask(p)] == 2 for t in R.values())]
print("bridge-only cases:",8,"eligible private pairs:",len(cases)-8,flush=True)
rows = {}
ranks = Counter()
for bs,p in cases:
    kept = [f for f in A+B+list(bs) if f not in p]
    inds = minor_indices(kept,p)
    N = len(inds)
    ix = np.arange(N,dtype=np.int32)
    signs = np.fromiter(((-1)**i.bit_count() for i in range(N)),np.int8,count=N)
    for field,tab in R.items():
        rho = tab[inds]-tab[mask(p)]
        nat = int(rho[-1])
        ranks[field, bool(p),nat] += 1
        rs = [r for r in (7,8) if r <= nat]
        if not rs:
            continue
        alpha = flag_counts(rho,max(rs)-1)
        loops = sum(1<<j for j in range(len(kept)) if rho[1<<j] == 0)
        for r in rs:
            g = gamma(alpha,r)
            # Independent constant-term check via the spanning-subset
            # formula for the Mobius number, after deleting loops.
            assert g[0] == (-1)**r * int(signs[(rho>=r)&((ix&loops)==0)].sum())
            H = chow(g,r)
            D = discriminant(g) if g[3] else None
            score = Fraction(D,g[0]**2*g[3]**2) if D is not None else None
            rows[bs,p,r,field] = g,H,D,score
            if (D is not None and D < 0) or (D is None and g[1]**2 < 4*g[0]*g[2]):
                print("FAIL",field,"kept",kept,"contract",C+list(p),"truncate",r,
                      "gamma",g,"H ascending",H,"disc",D,flush=True)

print("natural ranks (field,has_private_contractions,rank):", sorted(ranks.items()))
print("tested",len(rows),"distinct gamma by rank:",
      {r:len({v[0] for k,v in rows.items() if k[2]==r}) for r in (7,8)})
print("all gamma coefficients positive:",all(min(v[0])>0 for v in rows.values()))
cubics = {k:v for k,v in rows.items() if v[3] is not None}
print("genuine cubics",len(cubics),"positive discriminants",sum(v[2]>0 for v in cubics.values()))
for field in R:
    for r in (7,8):
        choices = [(v[3],k) for k,v in cubics.items() if k[2:]==(r,field)]
        if choices:
            print("minimum",field,r,*min(choices))

if cubics:
    best = min(v[3] for v in cubics.values())
    ties = [k for k,v in cubics.items() if v[3] == best]
    key = ties[0]
    other = key[:3]+("Q" if key[-1]=="F2" else "F2",)
    print("GLOBAL",key,"ties",ties)
    print("winner gamma,H,disc,normalized:",cubics[key])
    print("matched gamma,H,disc,normalized:",rows.get(other))

for r in (7,8):
    counts = Counter()
    for bs,p in cases:
        k = (bs,p,r)
        if k+("F2",) in cubics and k+("Q",) in cubics:
            delta = cubics[k+("F2",)][3]-cubics[k+("Q",)][3]
            counts["binary lower" if delta<0 else "binary higher" if delta>0 else "equal"] += 1
    print("matched score trends",r,dict(counts))
    gs = {v[0] for k,v in cubics.items() if k[2]==r}
    grid = sorted({Fraction(-i,j) for i in range(1,33) for j in range(1,97)},reverse=True)
    def ev(g,q):
        return sum(a*q.numerator**j*q.denominator**(3-j) for j,a in enumerate(g))
    s1 = next((q for q in sorted(grid,key=lambda x:(x.denominator,abs(x.numerator)))
               if gs and all(ev(g,q)<0 for g in gs)),None)
    s2 = next((q for q in sorted(grid,key=lambda x:(x.denominator,abs(x.numerator)))
               if s1 is not None and q<s1 and all(ev(g,q)>0 for g in gs)),None)
    if s2 is not None:
        print("common interior separators",r,s1,s2,"min signed cleared evaluations",
              min(-ev(g,s1) for g in gs),min(ev(g,s2) for g in gs))
```
