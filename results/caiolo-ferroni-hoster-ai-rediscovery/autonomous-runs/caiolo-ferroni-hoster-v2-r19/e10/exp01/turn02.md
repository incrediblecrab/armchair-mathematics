```python
from itertools import combinations_with_replacement
from functools import lru_cache
from math import comb, factorial, sqrt, frexp, ldexp
from collections import Counter
import numpy as np
import sympy as sp
import time

# Six entries are 12,13,14,23,24,34. Work only with coloopless rank-four
# N in this extension, so the bottom flat of M=N* is the empty set.
def profiles(n):
    pairs = [(a,b) for a in range(n-2) for b in range(min(a,n-a)+1)]
    for i,(a,b) in enumerate(pairs):
        for c,d in pairs[:i+1]:
            s = n-a-b-c-d
            if s < 0 or s > 2*c:
                continue
            for f in range(max(0,s-c),s//2+1):
                e = s-f
                if (e,f) > (c,d):
                    continue
                q = ((a,b),(c,d),(e,f))
                mult = 6
                for h in Counter(q).values():
                    mult //= factorial(h)
                unequal = sum(u != v for u,v in q)
                orientations = ((e,f),(f,e)) if unequal == 3 else ((e,f),)
                mult *= (1 << unequal)//len(orientations)
                for u,v in orientations:
                    m = (a,c,u,v,d,b)
                    if min(a+c+u,a+v+d,c+v+b,u+d+b) >= 2:
                        yield m,mult

def search(n):
    start = time.monotonic()
    r = n-4
    D = (r-1)//2
    fac = [factorial(i) for i in range(n+1)]
    C = [[comb(i,j) for j in range(i+1)] for i in range(n+1)]
    W = 3*n+2*fac[n].bit_length()+5
    B = 1 << W
    mask = B-1

    # Linear evaluation on rank words. Conditional on a permutation rank
    # word, count chains of subsets by cutting the word at prefix lengths.
    # To force X_s to be flat in X_t, insert any subset of the next ell
    # dependent elements, where ell is the initial zero-run after s.
    # The alternating binomial sum is (-1)^ell C(t-s-1,ell).
    # F represents n!-normalized chain weights before averaging over words.
    @lru_cache(None)
    def F(t,ones,last=False):
        if not t:
            return 1
        v = 0
        for s in range(t):
            tail = ones >> s
            if not tail:
                break
            ell = (tail & -tail).bit_length()-1
            j = tail.bit_count()
            a = C[t][s]*C[t-s-1][ell]*F(s,ones & ((1<<s)-1))
            if ell & 1:
                a = -a
            # Remove the overall (-1)^rank. Interior steps use -[j+1]_B;
            # the terminal step combines R_j-Q_j and uses -[j]_B.
            v += a - (a << (W*(j+(not last))))
        return v//(B-1)

    # In N the first two rank increases are at 1,2. Conditional on the
    # rank-two line L and rank-three plane P, |L|=k and |P|=l determine
    # the number of words with remaining increases at i,j.
    wt = {}
    full = (1<<n)-1
    for i in range(3,n-1):
        for j in range(i+1,n):
            ones = full ^ ((1<<(n-1))|(1<<(n-2))|(1<<(n-i))|(1<<(n-j)))
            wt[i,j] = (-1)**r * F(n,ones,True)
    inner = {(i,l):sum(fac[l-i]//fac[l-j+1]*fac[n-j]*wt[i,j]
                        for j in range(i+1,l+2))
             for l in range(3,n-1) for i in range(3,l+1)}
    F.cache_clear()
    grow = {}
    for l in range(3,n-1):
        for k in range(2,l):
            h = (l-k)*(n-l)*sum(fac[k]//fac[k-i+1]*inner[i,l]
                                  for i in range(3,k+2))
            coeff = []
            for _ in range(r):
                u = h & mask
                if u >= B//2:
                    u -= B
                coeff.append(u)
                h = (h-u) >> W
            assert h == 0 and coeff == coeff[::-1]
            g = []
            for t in range(D+1):
                u = coeff[t]
                g.append(u)
                for v,c in enumerate(C[r-1-2*t]):
                    coeff[t+v] -= u*c
            assert not any(coeff)
            grow[k,l] = sum(v << (W*t) for t,v in enumerate(g))

    # Each line-plane flag contributes grow[k,l]/n! in the gamma basis.
    # Start with one three-point plane for each triple. Subtract collinear
    # triples; replace the independent triples of each larger plane by
    # that plane's actual line counts. A plane of size >=4 either uses
    # a coordinate triangle or one edge plus a single opposite-edge point.
    triple = 3*grow[2,3]
    plane = {l:comb(l,2)*grow[2,l]-comb(l,3)*triple for l in range(4,n-1)}
    line = {(k,l):grow[k,l]-comb(k,2)*grow[2,l]+comb(k,3)*triple
            for l in plane for k in range(3,l)}
    @lru_cache(None)
    def triangle(a,b,c):
        l = a+b+c
        if l < 4 or l == max(a,b,c):
            return 0
        return plane[l] + sum(line[k,l] for k in (a,b,c) if k >= 3)
    @lru_cache(None)
    def edge(k,o):
        if k<3:
            return 0
        return -comb(k,3)*triple + (o*(plane[k+1]+line[k,k+1]) if o else 0)
    def polynomial(m):
        a,b,c,d,e,f = m
        h = (comb(n,3)*triple + triangle(a,b,d) + triangle(a,c,e)
             + triangle(b,c,f) + triangle(d,e,f)
             + sum(edge(k,o) for k,o in zip(m,reversed(m))))
        h,rem = divmod(h,fac[n])
        assert not rem and h > 0
        g = tuple((h >> (W*i)) & mask for i in range(D+1))
        assert not (h >> (W*(D+1))) and min(g)>0
        return g

    if n == 16:
        assert polynomial((10,0,0,3,3,0)) == (
            252,704317,60808707,802767646,2187989585,979706056)
        assert polynomial((10,1,2,2,1,0)) == (
            265,754965,66058811,881145170,2422284243,1092675968)

    # A numerical root estimate ONLY proposes rational separators. Every
    # claimed pass below is proved by exact alternating integer signs.
    bank = []
    first_miss = None
    def propose(g):
        rr = np.roots(list(reversed([float(c)/max(g) for c in g])))
        if any(abs(q.imag)>1e-7*max(1e-18,abs(q.real)) or q.real>=0 for q in rr):
            return ()
        rr = sorted(-q.real for q in rr)
        cuts = []
        for u,v in zip(rr,rr[1:]):
            mid = sqrt(u*v)
            mant,pow2 = frexp(mid)
            a,k = round(32*mant),pow2-5
            while not a%2:
                a//=2
                k+=1
            cuts.append((a<<max(0,k),max(0,-k)))
        return tuple(cuts)
    def proves(g,cuts):
        if len(cuts)!=D-1:
            return False
        for i,(a,k) in enumerate(cuts,1):
            v = g[-1]
            for j in range(1,D+1):
                v = (g[-1-j] << (k*j))-a*v
            if (-1)**i*v <= 0:
                return False
        return True

    count = labeled = fallback = 0
    unique = set()
    for m,orbit in profiles(n):
        g = polynomial(m)
        count += 1
        labeled += orbit
        if g in unique:
            continue
        unique.add(g)
        if any(proves(g,cuts) for cuts in bank):
            continue
        cuts = propose(g)
        if proves(g,cuts):
            bank.append(cuts)
            continue
        fallback += 1
        z = sp.Symbol("z")
        p = sp.Poly.from_list(list(reversed(g)),z)
        sq = p.sqf_part()
        neg = sq.count_roots(-sp.oo,0)
        if neg < sq.degree():
            sc = sq.sturm()
            def var(a):
                s = [sp.sign(v) for v in a if v]
                return sum(u!=v for u,v in zip(s,s[1:]))
            print("COUNTEREXAMPLE",m,g,"sqdeg",sq.degree(),"negative roots",neg,
                  "Sturm variations",var([(-1)**q.degree()*q.LC() for q in sc]),
                  var([q.eval(0) for q in sc]),flush=True)
            raise SystemExit
        if neg != D and first_miss is None:
            first_miss = (m,g,neg)
    print("n",n,"labeled",labeled,"orbits",count,"distinct gamma",len(unique),
          "degree",D,"separator systems",len(bank),"Sturm fallbacks",fallback,
          "first nonsimple",first_miss,"seconds",round(time.monotonic()-start,2),
          flush=True)
    if len(bank)==1:
        print("common cuts (-a/2^k, from zero):",bank[0],flush=True)

for n in (16,24,28,32,36,40):
    search(n)
```
