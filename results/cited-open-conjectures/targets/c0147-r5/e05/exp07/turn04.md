```python
from collections import Counter
from functools import cache
from fractions import Fraction
from itertools import product
from math import comb
from time import monotonic

def scan(k):
    mu = (2*k+1, k+2, k-1, 2)
    nu = tuple(sum(r >= j for r in mu) for j in range(1, mu[0]+1))
    n = sum(mu)

    @cache
    def cells(s):
        return tuple((i,j,r-j,sum(x >= j for x in s[i+1:]))
                     for i,r in enumerate(s) for j in range(1,r+1))

    D = sum(a+k*(l+1)-1 for _,_,a,l in cells(mu))
    assert D == 10*k*k+7*k-1
    L = D//2
    # (2.5) bounds the numerator's absolute coefficient sum by (6k)^n.
    # After division by (1-q)^n, this bounds every coefficient through L.
    bound = (6*k)**n * comb(n+L,n)
    w = (2*bound).bit_length()
    B = 1 << w
    bits = w*(L+1)
    mask = (1 << bits)-1

    def apply(z,shift,factors):
        if not z or shift > L:
            return 0
        z = (z << (w*shift)) & mask
        for e,h in factors:
            assert e > 0
            s = e*w
            if s >= bits:
                continue
            if h > 0:
                for _ in range(h):
                    z = (z-(z<<s)) & mask
            else:
                for _ in range(-h):
                    t = s
                    while t < bits:
                        z = (z+(z<<t)) & mask
                        t *= 2
        return z

    @cache
    def strips(s):
        return tuple((tuple(t for t in a if t),sum(s)-sum(a))
                     for a in product(*(range(y,x+1)
                         for x,y in zip(s,s[1:]+(0,)))))

    @cache
    def psi(s,r):
        old = r+(0,)*(len(s)-len(r))
        cols = {j for x,y in zip(old,s) for j in range(x+1,y+1)}
        f = Counter()
        for i,j,a,l in cells(s):
            if s[i] == old[i] or j > old[i] or j in cols:
                continue
            b = old[i]-j
            f[k*b+l+1] += 1
            f[k*(b+1)+l] -= 1
            f[k*a+l+1] -= 1
            f[k*(a+1)+l] += 1
        return tuple((e,h) for e,h in f.items() if h)

    def edges(state,m):
        s,u,v = state
        vb = m > 2*k
        pos = (m-1)%k
        need = v if vb else u
        for r,h in strips(s):
            if h > need or (pos == 0 and h != need) or len(r) >= m:
                continue
            a,b = (u,v-h) if vb else (u-h,v)
            if sum(r[k:]) <= a+b <= sum(r) and sum(r[2*k:]) <= b:
                yield (r,a,b), pos*h

    targets = [(k+2,3,1),(k+1,3,-1),(k+1,2,1),
               (k+3,2,-1),(k+3,1,1),(k+2,1,-1)]
    layers = {3*k:{(nu,u,v) for u,v,_ in targets}}
    for m in range(3*k,k,-1):
        layers[m-1] = {child for state in layers[m] for child,_ in edges(state,m)}

    last = {}
    for state in layers.pop(k):
        s,u,v = state
        assert u == v == 0 and len(s) <= k
        f = Counter()
        for i,j,a,l in cells(s):
            f[k*j-i] += 1
            f[k*a+l+1] -= 1
        last[state] = apply(1, sum(i for i,_,_,_ in cells(s)), f.items())

    for m in range(k+1,3*k+1):
        nxt = {}
        for state in layers.pop(m):
            s = state[0]
            nxt[state] = sum(apply(last[child],shift,psi(s,child[0]))
                             for child,shift in edges(state,m)) & mask
        last = nxt

    norm = Counter(k*a+l+1 for _,_,a,l in cells(nu))
    norm[1] -= n
    terms = []
    for u,v,sgn in targets:
        z = apply(last[nu,u,v],0,norm.items())
        half = []
        for _ in range(L+1):
            c = z & (B-1)
            if 2*c >= B:
                c -= B
            assert abs(c) <= bound
            half.append(sgn*c)
            z = (z-c) >> w
        terms.append(half)

    half = list(map(sum,zip(*terms)))
    full = [half[min(d,D-d)] for d in range(D+1)]
    if k == 3:
        # Compare *every* coefficient to the independent (2.1) computation.
        import sympy as sp
        q = sp.symbols("q")
        lo = [2,12,40,94,188,338,563,883,1313,1863,2562,3420,4440,5626,
              6974,8479,10139,11897,13721,15589,17452,19257,20958,22485,
              23826,24937,25747,26233,26402]
        cert = sp.Poly.from_list(lo+lo[-2::-1],q)*sp.Poly(q**8,q)
        for i,h in [(2,8),(3,7),(4,2),(6,2),(8,2)]:
            cert *= sp.Poly(sp.cyclotomic_poly(i,q),q)**h
        assert [int(cert.nth(d)) for d in range(D+1)] == full

    nz = [d for d,c in enumerate(full) if c]
    neg = [(d,c) for d,c in enumerate(full) if c < 0]
    print("k,D,support,positive,zero,negative:",k,D,(nz[0],nz[-1]),
          sum(c>0 for c in full),full.count(0),len(neg))
    print("edge,center,unimodal:",full[nz[0]],half[-1],
          all(a<=b for a,b in zip(half,half[1:])))
    # Does the first positive contribution alone dominate all subtractions?
    signed_as_expected = all(sgn*c >= 0 for row,(_,_,sgn) in zip(terms,targets)
                             for c in row)
    loss = [-sum(t[i] for t in (terms[1],terms[3],terms[5])) for i in range(L+1)]
    A = terms[0]
    if signed_as_expected and all(a or b == 0 for a,b in zip(A,loss)):
        ratio,d = max((Fraction(b,a),i) for i,(a,b) in enumerate(zip(A,loss)) if a)
        print("max coefficientwise subtraction / first term:",ratio,
              "at lower-half degree",d,"; strictly below 1:",ratio<1,flush=True)
    else:
        print("termwise dominance unavailable; six expected signs:",signed_as_expected,
              flush=True)
    if neg:
        print("candidate (mu,lambda',k,d,c):",mu,(3*k-1,k+2,3),k,*neg[0])
    for f in (cells,strips,psi):
        f.cache_clear()
    return bool(neg)

start = monotonic()
for k in range(3,13):
    if scan(k):
        break
    print("elapsed seconds:",round(monotonic()-start,1),flush=True)
    if monotonic()-start > 175:
        break
```
