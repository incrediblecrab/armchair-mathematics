```python
from itertools import product
from functools import cache
from math import comb, prod
from fractions import Fraction
from collections import Counter
import sympy as sp

# Evaluate the incidence recurrence at B and recover every coefficient as a digit.
# By Theorem 4.9, H*(1) <= 2^(r-1) times the number of maximal chains:
# the contributing flag-h entries count disjoint classes of labeled chains.
# There are at most n^r such chains (their label sequences determine them).
B = 1 << 192
RMAX = 17
powers = [B**i for i in range(RMAX + 1)]
A = [(-1)**i * sum(powers[:i+1]) for i in range(RMAX + 1)]
rhs = [(-B)**i for i in range(RMAX + 1)]

# Bottom row of A^{-1} on Boolean intervals.
F = [1]
for j in range(1, RMAX + 1):
    F.append(-sum(comb(j, h)*F[h]*A[j-h] for h in range(j)))
FA = [[F[j]*A[d-j] for j in range(d+1)] for d in range(RMAX+1)]

def canonical(blocks):
    return tuple(sorted((n if a > 1 else 1, a) for n, a in blocks if a))

@cache
def upper(blocks):
    # Top-column recurrence for a product of uniform flat lattices.
    if not blocks:
        return 1
    r = sum(a for n, a in blocks)
    sums = [0]*(r+1)
    choices = [[(j, comb(n,j), (n-j,a-j)) for j in range(a)]
               + [(a,1,(0,0))] for n,a in blocks]
    for v in product(*choices):
        d = sum(j for j,w,b in v)
        if d:
            sums[d] += prod(w for j,w,b in v)*upper(canonical(b for j,w,b in v))
    return rhs[r] - sum(A[d]*sums[d] for d in range(1,r+1))

def decode(p,r):
    assert p > 0
    h = []
    for _ in range(r):
        p,c = divmod(p,B)
        h.append(c)
    assert p == 0 and h == h[::-1] and h[0] > 0
    g = []
    for i in range((r-1)//2+1):
        g.append(h[i]-sum(c*comb(r-1-2*j,i-j) for j,c in enumerate(g)))
    assert all(c > 0 for c in g)
    return h,g

def setup(n,a):
    m = len(n)
    full = (1<<m)-1
    asum = sum(a)
    kmax = min(RMAX-asum,sum(n)-asum-1)
    assert 2**(RMAX-1)*sum(n)**RMAX < B
    slack = [sum(n[i]-a[i] for i in range(m) if mask>>i&1)
             for mask in range(full+1)]
    ks = sorted({v+j for v in slack[1:full] for j in (-1,0,1)
                 if max(1,9-asum) <= v+j <= kmax})
    if not ks:
        return ks,None
    # In a flat with e<k all subintervals below it are Boolean.
    # For each set of full blocks, count their low-excess suboccupancies
    # by cardinality and excess. Nonfull blocks of an upper flat are free here.
    low = [{(0,0):1}]
    groups = {}
    for mask in range(1,full+1):
        bit = mask & -mask
        i = bit.bit_length()-1
        table = {}
        for (j,e),cnt in low[mask^bit].items():
            for s in range(min(n[i],RMAX-1-j,a[i]+kmax-1-e)+1):
                key = (j+s,e+max(0,s-a[i]))
                table[key] = table.get(key,0)+cnt*comb(n[i],s)
        low.append(table)
        if slack[mask] < min(ks):
            continue
        outside = [i for i in range(m) if not (mask>>i&1)]
        data = Counter()
        for v in product(*(range(a[i]) for i in outside)):
            mult = prod(comb(n[i],s) for i,s in zip(outside,v))
            child = canonical((n[i]-s,a[i]-s) for i,s in zip(outside,v))
            data[sum(v)] += mult*upper(child)
        groups[mask] = (sum(a[i] for i in range(m) if mask>>i&1),data)

    def evaluate(k):
        r = asum+k
        result = 0
        for mask,(fixed,data) in groups.items():
            if slack[mask] < k:
                continue
            counts = [0]*r
            for (j,e),cnt in low[mask].items():
                if e < k:
                    assert j < r
                    counts[j] += cnt
            if mask == full:
                result += sum(c*F[j]*rhs[r-j] for j,c in enumerate(counts))
            prev = 0
            for u,weight in sorted(data.items()):
                for _ in range(u-prev):
                    counts = [counts[0]]+[x+y for x,y in zip(counts,counts[1:])]
                prev = u
                d = k+fixed+u
                # Pair a low flat with an upper extension. Counting the same
                # pairs from above gives binom(t_i,s_i) per block.
                assert not any(counts[d:])
                result -= weight*sum(c*f for c,f in zip(counts,FA[d]))
        return decode(result,r)
    return ks,evaluate

def direct(n,a,k):
    # Independent uneliminated top-column recurrence on all occupancy types.
    flats = {}
    for v in product(*(range(b+1) for b in n)):
        e = sum(max(0,s-c) for s,c in zip(v,a))
        if e < k or all(s<c or s==b for s,c,b in zip(v,a,n)):
            flats[v] = sum(v)-max(0,e-k)
    p = {}
    for s in sorted(flats,key=flats.get,reverse=True):
        p[s] = rhs[flats[n]-flats[s]] - sum(
            A[flats[t]-flats[s]]*z*prod(comb(b-i,j-i) for b,i,j in zip(n,s,t))
            for t,z in p.items() if all(i<=j for i,j in zip(s,t)))
    return decode(p[(0,)*len(n)],flats[n])

grid = sorted({Fraction(j,4)*Fraction(2)**i for i in range(-20,11)
               for j in (4,5,6,7)})
def sign(c):
    return (c>0)-(c<0)

def grid_certificate(g):
    d = len(g)-1
    last,changes = sign(g[0]),0
    sectors = [set() for _ in range(d+1)]
    for q in grid:
        a,b = -q.numerator,q.denominator
        v,bp = g[-1],1
        for c in reversed(g[:-1]):
            bp *= b
            v = v*a+c*bp
        s = sign(v)
        if s:
            changes += s != last
            if changes <= d:
                sectors[changes].add(q)
            last = s
    changes += last != (-1)**d*sign(g[-1])
    return changes,sectors

x = sp.symbols("x")
def sturm_data(h):
    p = sp.Poly.from_list(h[::-1],x,domain=sp.QQ)
    out = []
    for f,m in p.sqf_list()[1]:
        chain = f.sturm()
        def var(seq):
            signs = [sp.sign(v) for v in seq if v]
            return sum(a!=b for a,b in zip(signs,signs[1:]))
        V = (var([v.LC()*(-1)**v.degree() for v in chain]),
             var([v.eval(0) for v in chain]),var([v.LC() for v in chain]))
        out.append((f.as_expr(),m,V))
    return out

n0,a0 = (3,5,7),(1,2,3)
ks,ev = setup(n0,a0)
for k in ks:
    assert ev(k) == direct(n0,a0,k)
print("Direct occupancy cross-check:",n0,a0,ks,flush=True)

size_lists = [(2,3,4,5,6,7),(3,5,8,13,21,34),(2,4,7,12,24,57),
              (3,4,6,7,8,10),(2,5,6,13,17,101),(3,6,9,13,18,26)]
cases,profiles,common = Counter(),Counter(),{}
fallback = 0
for m in range(3,7):
    for seq in size_lists:
        n = seq[:m]
        aa = {tuple(min(n[i]-1,z[i%len(z)]) for i in range(m))
              for z in [(1,),(2,),(3,),(1,2),(2,1),(3,1,2),(1,3,2),
                        (1,2,2,3),(2,1,3,1),(1,1,1,4),(1,4,1,1)]}
        for a in sorted(aa):
            ks,ev = setup(n,a)
            if ks:
                profiles[m] += 1
            for k in ks:
                h,g = ev(k)
                r = k+sum(a)
                changes,sects = grid_certificate(g)
                d = len(g)-1
                if changes != d:
                    fallback += 1
                    cert = sturm_data(h)
                    neg = sum(mult*(V[0]-V[1]) for f,mult,V in cert)
                    if neg != r-1:
                        print("CANDIDATE",n,a,k,"H ascending",h,"Sturm",cert,flush=True)
                        raise SystemExit
                else:
                    if r not in common:
                        common[r] = sects
                    else:
                        common[r] = [u&v for u,v in zip(common[r],sects)]
                cases[m,r] += 1
                if n == (3,6,9,13) and a == (1,2,2,3) and k in (5,6,7):
                    print("Transition",n,a,k,"gamma ascending",g,flush=True)
    print("Completed blocks",m,"profiles",profiles[m],"rank counts",
          [cases[m,r] for r in range(9,18)],flush=True)
print("Total",sum(cases.values()),"Sturm fallbacks",fallback)
for r,sets in sorted(common.items()):
    print("Rank",r,"shared separator magnitudes",
          [str(sorted(v)[len(v)//2]) if v else None for v in sets[1:-1]])
```
