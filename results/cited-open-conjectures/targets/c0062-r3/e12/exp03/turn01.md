```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import accumulate, product
from math import comb, factorial, prod
import numpy as np

def experiment(m):
    lam, mu = (m+3, m+1, m), (m+1, m, m-1, 4)
    n = sum(lam)
    Q = sum(comb(s, 2) for s in lam)
    T = n + sum(i*s for i, s in enumerate(mu))
    gaps = [sum(lam[:j])-sum(mu[:j]) for j in (1, 2, 3)]
    interval = []
    for g in product(*(range(v+1) for v in gaps)):
        cuts = [0] + [sum(mu[:j])+g[j-1] for j in (1, 2, 3)] + [n]
        w = tuple(b-a for a, b in zip(cuts, cuts[1:]))
        if min(w) >= 0 and w == tuple(sorted(w, reverse=True)):
            interval.append(tuple(x for x in w if x))
    interval.sort(reverse=True)
    assert interval[0] == lam and interval[-1] == mu

    def dominates(v, w):
        return all(sum(v[:j]) >= s for j, s in enumerate(accumulate(w), 1))

    @cache
    def children(v, remove):
        ranges = [range(b, a+1) for a, b in zip(v, v[1:]+(0,))]
        return tuple(tuple(s for s in y if s) for y in product(*ranges)
                     if sum(v)-sum(y) == remove)

    @cache
    def strip(v, y):
        # Monic horizontal branching: product of b_y(cell)/b_v(cell)
        # in changed rows, excluding every changed column.
        old = y+(0,)*(len(v)-len(y))
        changed = {c for a,b in zip(old,v) for c in range(a+1,b+1)}
        f = Counter()
        for i, (s, r) in enumerate(zip(old, v)):
            if s == r:
                continue
            for c in range(1, s+1):
                if c in changed:
                    continue
                leg = sum(z >= c for z in v[i+1:])
                a, A = s-c, r-c
                f[a,leg+1] += 1
                f[A+1,leg] += 1
                f[a+1,leg] -= 1
                f[A,leg+1] -= 1
        return tuple((a,b,e) for (a,b),e in f.items() if e)

    def apply(poly, factors):
        out = poly.copy()
        nq, nt = out.shape
        for a,b,e in factors:
            assert a or b
            if a >= nq or b >= nt:
                continue
            for _ in range(abs(e)):
                if e > 0:
                    out[a:,b:] = out[a:,b:] - out[:nq-a,:nt-b]
                else:
                    # 1/(1-X) = (1+X)(1+X^2)(1+X^4)... in the truncation.
                    A,B = a,b
                    while A < nq and B < nt:
                        out[A:,B:] = out[A:,B:] + out[:nq-A,:nt-B]
                        A,B = 2*A,2*B
        return out

    ones = [np.zeros((1,T+2), dtype=object),
            np.zeros((Q+2,T+2), dtype=object)]
    for p in ones:
        p[0,0] = 1

    @cache
    def mon(v, w, mac):
        if v == w:
            return ones[mac]
        ans = np.zeros_like(ones[mac])
        for y in children(v, w[-1]):
            if dominates(y, w[:-1]):
                ans += apply(mon(y, w[:-1], mac), strip(v,y))
        return ans

    @cache
    def kostka(v, w):
        if v == w:
            return 1
        return sum(kostka(y,w[:-1]) for y in children(v,w[-1])
                   if dominates(y,w[:-1]))

    def at2(cs):
        return sum(int(c) << j for j,c in enumerate(cs) if c)

    # Invert the monic HL monomial matrix on exactly [mu,lam].
    coords, schur_at2 = {}, {}
    for w in interval:
        p = mon(lam,w,1).copy()
        s = kostka(lam,w)
        for v, pv in coords.items():
            if not dominates(v,w):
                continue
            hl = mon(v,w,0)[0]
            s -= schur_at2[v]*at2(hl)
            for b,c in enumerate(hl):
                if c:
                    p[:,b:] -= c*pv[:,:p.shape[1]-b]
        coords[w], schur_at2[w] = p,s

    hooks = [(r-c,1+sum(s>=c for s in lam[i+1:]),1)
             for i,r in enumerate(lam) for c in range(1,r+1)]
    f = apply(coords[mu],hooks)
    assert not any(f[Q+1,:]) and not any(f[:,T+1]) and not any(f[0,:])
    terms = [(a,b,int(f[a,b])) for a in range(Q+1) for b in range(T+1) if f[a,b]]
    # Independent q=t check: the monic source is Schur, so all strip weights are 1.
    assert sum(c << (a+b) for a,b,c in terms) == (
        schur_at2[mu]*prod(1-2**(a+b) for a,b,_ in hooks))
    mon.cache_clear()
    deg_t = max(b for a,b,c in terms)
    L = max(0,deg_t-n)
    h = [[0]*n for _ in range(Q+1)]
    for a,b,c in terms:
        for j in range(min(n-1,b)+1):
            h[a][j] += (-1)**j*comb(b,j)*c

    # B[a][r] is the z^r coefficient of (n-1)! times the a-th
    # binomial-layer polynomial. Substitute z=(p-v*a)K, k=v*K.
    D = factorial(n-1)
    B = [[0]*n for _ in range(Q+1)]
    rising = [1]
    for r in range(n):
        scale = D//factorial(r)
        for a, row in enumerate(h):
            c = row[n-1-r]*scale
            if c:
                for l,s in enumerate(rising):
                    B[a][l] += c*s
        rising = [(r+1)*s+u for s,u in zip(rising+[0],[0]+rising)]

    def direct(k,d):
        return sum(c*comb(d-a*k-b+n-1,n-1)
                   for a,b,c in terms if d >= a*k+b)

    print("m, interval, n, Q, q-support endpoints, deg_t, terms:",
          m,len(interval),n,Q,(min(a for a,b,c in terms),max(a for a,b,c in terms)),
          deg_t,len(terms),flush=True)
    for off,v in [(1,3),(1,2),(2,3)]:
        signs, degrees, zeros = Counter(), Counter(), []
        smallest = None
        for i in range(Q):
            p = v*i+off
            poly = [sum(B[a][r]*(p-v*a)**r for a in range(i+1)) for r in range(n)]
            r = next((r for r in reversed(range(n)) if poly[r]), -1)
            if r < 0:
                signs["zero"] += 1
                zeros.append(i)
                continue
            lc = Fraction(poly[r],D*v**r)
            degrees[r] += 1
            signs["positive" if lc>0 else "negative"] += 1
            if smallest is None or lc < smallest[0]:
                smallest = (lc,Fraction(p,v),r)
            K = L//off+1
            if lc < 0:
                while sum(c*K**j for j,c in enumerate(poly)) >= 0:
                    K *= 2
                k,d = v*K,p*K
                A = direct(k,d)
                assert A < 0 and D*A == sum(c*K**j for j,c in enumerate(poly))
                print("WITNESS lam, mu, k, d, A, x, degree, lc:",
                      lam,mu,k,d,A,Fraction(p,v),r,lc,flush=True)
            elif i == Q//2 and v == 2:
                A = direct(v*K,p*K)
                assert D*A == sum(c*K**j for j,c in enumerate(poly))
                print("middle-ray benchmark k,d,A:",v*K,p*K,A,flush=True)
        print("offset, signs, nonzero degrees, zero i, minimum (lc,x,degree):",
              f"{off}/{v}",dict(signs),dict(degrees),zeros,
              tuple(map(str,smallest)) if smallest else None,flush=True)

for m in (5,6,7):
    experiment(m)
```
