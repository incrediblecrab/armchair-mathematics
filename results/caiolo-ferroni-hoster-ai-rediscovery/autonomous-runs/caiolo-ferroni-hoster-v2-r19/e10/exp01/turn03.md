```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import comb, factorial
from operator import mul
from time import monotonic
import sympy as sp

def gamma(c):
    c = list(c)
    assert c == c[::-1]
    d = len(c)-1
    g = []
    for i in range(d//2+1):
        a = c[i]
        g.append(a)
        for j in range(d-2*i+1):
            c[i+j] -= a*comb(d-2*i,j)
    assert not any(c)
    return tuple(g)

def euler_gamma(t):
    c = [1]
    for s in range(2,t+1):
        c = [(j+1)*u + (s-j)*v for j,(u,v) in
             enumerate(zip(c+[0],[0]+c))]
    return gamma(c)

def atminus(g,t):
    a,b = t.as_integer_ratio()
    v = g[-1]
    for j in range(1,len(g)):
        v = (g[-1-j] << ((b.bit_length()-1)*j)) - a*v
    return v

def isolate(g,n):
    grid = sorted({Fraction(j,16)*Fraction(2)**k
                   for k in range(-n-5,2*n.bit_length()+1)
                   for j in range(16,32)})
    intervals = []
    old,qold = g[0],Fraction(0)
    for q in grid:
        v = atminus(g,q)
        if not v:
            intervals.append((q,q))
        elif old*v < 0:
            a,b,u = qold,q,old
            for _ in range(14):
                mid = (a+b)/2
                h = atminus(g,mid)
                if h == 0:
                    a = b = mid
                    break
                if h*u>0:
                    a = mid
                else:
                    b = mid
            intervals.append((a,b))
        old,qold = v,q
    return intervals

def lower_forms(intervals,D,n):
    # For |z| in [a,b], bound each signed monomial from below using
    # either a^j or b^j. A common positive rescaling and downward
    # integer rounding preserve the lower bound against nonnegative g.
    scale = 1 << (factorial(n).bit_length()+n+12)
    out = []
    for i,(a,b) in enumerate(intervals,1):
        q = max(a.denominator,b.denominator)
        v,w = int(a*q),int(b*q)
        weights = [q**(D-j)*(v**j if (i+j)%2==0 else -w**j)
                   for j in range(D+1)]
        norm = max(map(abs,weights))
        out.append(tuple(h*scale//norm for h in weights))
    return out

def passes(g,forms):
    return all(sum(map(mul,g,f))>0 for f in forms)

def profiles(n):
    # All S4 orbits of rank-four profiles, now INCLUDING coloops.
    # The three unordered opposite pairs may be permuted; an even
    # number of their orientations may be reversed.
    pairs = [(a,b) for a in range(n-1) for b in range(min(a,n-a)+1)]
    for i,(a,b) in enumerate(pairs):
        for c,d in pairs[:i+1]:
            s = n-a-b-c-d
            if s<0 or s>2*c:
                continue
            for f in range(max(0,s-c),s//2+1):
                e = s-f
                if (e,f)>(c,d):
                    continue
                q = ((a,b),(c,d),(e,f))
                mult = 6
                for t in Counter(q).values():
                    mult //= factorial(t)
                unequal = sum(u!=v for u,v in q)
                orientations = ((e,f),(f,e)) if unequal==3 else ((e,f),)
                mult *= (1<<unequal)//len(orientations)
                for u,v in orientations:
                    if min(a+c+u,a+v+d,b+c+v,b+u+d)>0:
                        yield (a,c,u,v,d,b),mult

def build(n):
    r = n-4
    fac = [factorial(i) for i in range(n+1)]
    C = [[comb(i,j) for j in range(i+1)] for i in range(n+1)]
    W = 3*n+2*fac[n].bit_length()+5
    B = 1<<W
    mask = B-1

    # QH*=R chain expansion averaged over permutation rank words.
    # At s>0 impose prefix flatness in the following prefix by
    # inclusion-exclusion. At s=0 use the formal bottom, with no
    # flatness indicator. This also handles loops in M: its actual
    # bottom has rank zero and lies below every positive-rank flat.
    @lru_cache(None)
    def F(t,ones,last=False):
        if not t:
            return 1
        j = ones.bit_count()
        if not j:
            return 0
        v = 1 - (1 << (W*(j+(not last))))
        for s in range(1,t):
            tail = ones >> s
            if not tail:
                break
            prefix = ones & ((1<<s)-1)
            if not prefix:
                continue
            ell = (tail & -tail).bit_length()-1
            j = tail.bit_count()
            a = C[t][s]*C[t-s-1][ell]*F(s,prefix)
            if ell&1:
                a = -a
            v += a - (a << (W*(j+(not last))))
        ans,rem = divmod(v,B-1)
        assert not rem
        return ans

    wt = {}
    full = (1<<n)-1
    for i in range(3,n):
        for j in range(i+1,n+1):
            ones = full ^ ((1<<(n-1))|(1<<(n-2))|(1<<(n-i))|(1<<(n-j)))
            wt[i,j] = (-1)**r * F(n,ones,True)
    F.cache_clear()
    inner = {(i,l):sum(fac[l-i]//fac[l-j+1]*fac[n-j]*wt[i,j]
                        for j in range(i+1,l+2))
             for l in range(3,n) for i in range(3,l+1)}
    grow = {}
    for l in range(3,n):
        for k in range(2,l):
            h = (l-k)*(n-l)*sum(fac[k]//fac[k-i+1]*inner[i,l]
                                  for i in range(3,k+2))
            coeff = []
            for _ in range(r):
                u = h & mask
                if u>=B//2:
                    u -= B
                coeff.append(u)
                h = (h-u)>>W
            assert h==0
            grow[k,l] = sum(v << (W*j) for j,v in enumerate(gamma(coeff)))

    triple = 3*grow[2,3]
    baseline = comb(n,3)*triple
    plane = {l:comb(l,2)*grow[2,l]-comb(l,3)*triple for l in range(4,n)}
    line = {(k,l):grow[k,l]-comb(k,2)*grow[2,l]+comb(k,3)*triple
            for l in plane for k in range(3,l)}

    @lru_cache(None)
    def triangle(a,b,c):
        l = a+b+c
        if l<4 or l==max(a,b,c):
            return 0
        return plane[l] + sum(line[k,l] for k in (a,b,c) if k>=3)

    @lru_cache(None)
    def edge(k,o):
        if k<3:
            return 0
        return -comb(k,3)*triple + (o*(plane[k+1]+line[k,k+1]) if o else 0)

    def packed(m):
        a,b,c,d,e,f = m
        return (baseline + triangle(a,b,d) + triangle(a,c,e)
                + triangle(b,c,f) + triangle(d,e,f)
                + edge(a,f)+edge(f,a)+edge(b,e)+edge(e,b)+edge(c,d)+edge(d,c))

    def unpack(h):
        h,rem = divmod(h,fac[n])
        assert not rem
        g = tuple((h>>(W*j)) & mask for j in range((r-1)//2+1))
        assert not (h>>(W*len(g))) and min(g)>0 and sum(g)<=fac[n]
        return g
    return packed,unpack

def run(n):
    t = monotonic()
    D = (n-5)//2
    eg = euler_gamma(n-5)
    roots = isolate(eg,n)
    assert len(roots)==len(eg)-1 and len(roots) in (D-1,D)
    forms = lower_forms(roots,D,n)
    packed,unpack = build(n)
    if n==16:
        assert unpack(packed((10,0,0,3,3,0))) == (
            252,704317,60808707,802767646,2187989585,979706056)
        assert unpack(packed((10,1,2,2,1,0))) == (
            265,754965,66058811,881145170,2422284243,1092675968)

    # Independent uniform control with two coloops of N:
    # N=U_{2,n-2} plus two coloops, and si(M)=U_{n-4,n-2}.
    r,nn = n-4,n-2
    h = [comb(nn-1,r-1)] + [0]*(r-1)
    A = [1]
    for j in range(r-1):
        if j>=2:
            A = [(k+1)*u+(j-k)*v for k,(u,v) in enumerate(zip(A+[0],[0]+A))]
        factor = comb(nn,j)*comb(nn-j-1,r-j-1)
        for p,a in enumerate(A):
            for q in range(1,r-j):
                h[p+q] += a*factor
    assert unpack(packed((n-2,0,0,0,0,2)))==gamma(h)

    seen,bank = set(),[]
    labeled = orbits = misses = fallback = 0
    example = None
    for m,count in profiles(n):
        orbits += 1
        labeled += count
        p = packed(m)
        if p in seen:
            continue
        seen.add(p)
        g = unpack(p)
        if passes(g,forms):
            continue
        misses += 1
        if example is None:
            example = m
        if any(passes(g,b) for b in bank):
            continue
        rr = isolate(g,n)
        if len(rr)==D:
            mid = [(u[1]+v[0])/2 for u,v in zip(rr,rr[1:])]
            b = lower_forms([(v,v) for v in mid],D,n)
            if passes(g,b):
                bank.append(b)
                continue
        fallback += 1
        z = sp.Symbol("z")
        a = sp.Poly.from_list(list(reversed(g)),z)
        sq = a.sqf_part()
        neg = sq.count_roots(-sp.oo,0)
        if neg<sq.degree():
            sc = sq.sturm()
            def var(seq):
                s = [sp.sign(v) for v in seq if v]
                return sum(i!=j for i,j in zip(s,s[1:]))
            print("COUNTEREXAMPLE",m,g,"sqdeg",sq.degree(),"negative",neg,
                  "Sturm",var([(-1)**v.degree()*v.LC() for v in sc]),
                  var([v.eval(0) for v in sc]),flush=True)
            raise SystemExit
        if sq.degree()!=D:
            print("REPEATED ROOT (not failure)",m,g,neg,flush=True)
    if n==16:
        assert (labeled,orbits,len(seen))==(19737,925,756)
    if n==20:
        assert (labeled,orbits,len(seen))==(52206,2360,2098)
    print(n,labeled,orbits,len(seen),misses,example,len(bank),fallback,
          round(monotonic()-t,2),flush=True)
    return labeled,orbits,len(seen),misses,fallback

print("n | rank-4 profiles incl. coloops | S4 orbits | gamma count | "
      "Eulerian interval misses | first miss | backup systems | Sturm fallbacks | sec",
      flush=True)
start = monotonic()
tot = [0]*5
for n in range(9,53):
    before = monotonic()
    tot = list(map(int.__add__,tot,run(n)))
    print("Cumulative from n=9:",tot,flush=True) if n in (20,40,44,48,52) else None
    if monotonic()-start + 1.5*(monotonic()-before) > 267:
        break
print("FINAL range 9..",n,"totals",tot,flush=True)
```
