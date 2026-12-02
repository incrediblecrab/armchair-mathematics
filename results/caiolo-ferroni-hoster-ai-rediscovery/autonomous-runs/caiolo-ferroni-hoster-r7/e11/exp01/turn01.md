```python
from itertools import product
from math import comb, gcd
from collections import Counter
from fractions import Fraction
from functools import lru_cache

C = lru_cache(maxsize=32768)(comb)

def flat_types(slots, sizes):
    u, s, v, w = slots
    A, B, DUMMY, D = sizes
    Csize = DUMMY
    h, r = u+s+v, sum(slots)

    def abc(a, b, c):
        return min(a+b+c, s+a+c, u+s+c, s+v+a, h)

    def occupancies(n, cap):
        # If cap <= k < n, another clone cannot raise rank.
        return list(range(min(n+1, cap))) + ([n] if n >= cap else [])

    flats = []
    for a, b, c in product(occupancies(A, u+s), occupancies(B, s),
                           occupancies(Csize, s+v)):
        k = abc(a, b, c)
        if ((a < A and abc(a+1, b, c) == k)
            or (b < B and abc(a, b+1, c) == k)
            or (c < Csize and abc(a, b, c+1) == k)):
            continue
        # Below total rank r, the full rank is exactly abc(a,b,c)+d.
        for d in range(min(D, r-1-k)+1):
            flats.append((k+d, (a,b,c,d)))
    flats.append((r, sizes))
    flats.sort()
    assert flats[0] == (0, (0,0,0,0)) and flats[-1] == (r, sizes)
    assert abc(A,B,0)+abc(0,B,Csize)-abc(0,B,0)-abc(A,B,Csize) == s-min(s,B)
    return flats, lambda a,b,c,d: min(r, abc(a,b,c)+d)

@lru_cache(None)
def boolean_flags(k):
    out = [1]
    for j in range(1, k):
        out.extend(C(k,j)*z for z in boolean_flags(j))
    return out

def gamma_from_flags(slots, sizes):
    flats, rank = flat_types(slots, sizes)
    data, ids, rows = [], {}, []
    for k,F in flats:
        if sum(F) == k:
            core = (0,0,0,0)
        else:
            core = []
            for i,n in enumerate(F):
                G = list(F)
                G[i] -= 1
                core.append(n if n and rank(*G) == k else 0)
            core = tuple(core)
        # A restriction is its non-coloops plus a free summand. Equal core
        # occupancies and equal rank thus give isomorphic lower intervals.
        key = (k,core)
        if key not in ids:
            if not any(core):
                f = boolean_flags(k)
            else:
                counts = Counter()
                a,b,c,d = F
                for j,(aa,bb,cc,dd),idx in rows:
                    if 0 < j < k and aa <= a and bb <= b and cc <= c and dd <= d:
                        counts[idx] += C(a,aa)*C(b,bb)*C(c,cc)*C(d,dd)
                f = [1] + [0]*((1 << (k-1))-1)
                for idx,n in counts.items():
                    j, lower = data[idx]
                    start = 1 << (j-1)
                    for i,z in enumerate(lower):
                        f[start+i] += n*z
            ids[key] = len(data)
            data.append((k,f))
        rows.append((k,F,ids[key]))

    r = sum(slots)
    d = r-1
    beta = data[rows[-1][2]][1].copy()
    for i in range(d):
        bit = 1 << i
        for start in range(bit, 1 << d, 2*bit):
            for j in range(start, start+bit):
                beta[j] -= beta[j-bit]
    assert min(beta) >= 0
    g = [0]*(d//2+1)
    for S in range(1 << (d-1)):
        if not (S & (S << 1)):
            g[S.bit_count()] += beta[((1 << d)-1)^S]
    return g, flats

def trim(a):
    while a and not a[-1]:
        a.pop()
    return a

def primitive(a):
    trim(a)
    if a:
        h = gcd(*a)
        if h > 1:
            a = [z//h for z in a]
    return a

def sturm(coeff):
    p = trim(list(coeff))
    assert p
    zeros = 0
    while p[0] == 0:
        p.pop(0)
        zeros += 1
    seq = [primitive(p)]
    if len(p) > 1:
        seq.append(primitive([i*p[i] for i in range(1,len(p))]))
        while True:
            a, b = seq[-2][:], seq[-1][:]
            if b[-1] < 0:
                b = [-z for z in b]
            while len(a) >= len(b):
                off, lead = len(a)-len(b), a[-1]
                a = [b[-1]*z for z in a]
                for j,z in enumerate(b):
                    a[off+j] -= lead*z
                a = primitive(a)
            if not a:
                break
            seq.append([-z for z in a])
    def variations(values):
        signs = [z > 0 for z in values if z]
        return sum(a != b for a,b in zip(signs,signs[1:]))
    V = (variations([a[-1]*(-1)**(len(a)-1) for a in seq]),
         variations([a[0] for a in seq]), variations([a[-1] for a in seq]))
    return zeros, len(p)-1, len(p)-len(seq[-1]), V

def chow_from_gamma(g,r):
    h = [0]*r
    for i,z in enumerate(g):
        for j in range(r-2*i):
            h[i+j] += z*C(r-1-2*i,j)
    return h

def direct_inversion(flats):
    # Matrix entry (i,j) aggregates over lower flats of type i for one
    # fixed upper flat of type j. This preserves incidence convolution.
    n = len(flats)
    R = flats[-1][0]
    Z = [[] for _ in flats]
    for i,(k,F) in enumerate(flats):
        for j in range(i+1,n):
            l,G = flats[j]
            if l > k and all(a <= b for a,b in zip(F,G)):
                mult = 1
                for a,b in zip(F,G):
                    mult *= C(b,a)
                Z[i].append((j,mult))
    H = [None]*n
    H[-1] = [1]
    for i in range(n-2,-1,-1):
        k = flats[i][0]
        mu = [0]*n
        mu[i] = 1
        rev = {j:[0]*(flats[j][0]-k+1) for j,_ in Z[i]}
        for l in range(i,n):
            m = mu[l]
            if not m:
                continue
            e = flats[l][0]-k
            if l != i:
                rev[l][e] += m
            for j,z in Z[l]:
                mu[j] -= m*z
                rev[j][e] += m*z
        out = [0]*(R-k)
        for j,p in rev.items():
            gap = len(p)-1
            sign = (-1)**gap
            assert sum(p) == 0
            q = 0
            for t in range(gap):
                q -= sign*p[t]
                for e,y in enumerate(H[j]):
                    out[t+e] += q*y
            assert q == sign*p[-1]
        H[i] = out
    return H[0]

assert sturm([0,2,5,4,1]) == (1,3,2,(2,0,0))  # t(t+1)^2(t+2)
assert sturm([1,0,1])[-1] == (1,1,1)

profiles = [(0,0,0),(0,0,23),(0,47,0),(59,0,0),(0,47,11),
            (59,0,13),(2,3,2),(53,61,23),(65536,1,16),
            (1,65536,0),(7,0,65536)]
total = 0
for r in range(5,11):
    regimes, shapes = Counter(), Counter()
    best = None
    for s in range(2,r-2):
        for u in range(1,r-s-1):
            for v in range(u,r-s-u):
                w = r-u-s-v
                slots = (u,s,v,w)
                for B in [*range(1,s+1),s+1,2*s+3,65537]:
                    for da,dc,dd in profiles:
                        sizes = (u+s+1+da,B,v+s+1+dc,w+dd)
                        g, flats = gamma_from_flags(slots,sizes)
                        z,deg,sf,V = sturm(g)
                        regimes[(B>s)-(B<s)] += 1
                        shapes[z,deg,sf,V] += 1
                        total += 1
                        hit = V[0]-V[1] != sf
                        sample = slots == (1,2,1,1) and B in (1,2,3) and (da,dc,dd) == (0,0,0)
                        if hit or sample:
                            H = direct_inversion(flats)
                            assert H == chow_from_gamma(g,r)
                            print("HIT" if hit else "direct check",
                                  "slots",slots,"sizes",sizes,"flat types",len(flats),
                                  "Gamma ascending",g,"Gamma Sturm",(z,deg,sf,V),
                                  "H ascending",H,"H Sturm",sturm(H),flush=True)
                            if hit:
                                raise SystemExit
                        m = len(g)-1
                        for i in range(1,m):
                            den = g[i-1]*g[i+1]*(i+1)*(m-i+1)
                            if den:
                                ratio = Fraction(g[i]**2*i*(m-i),den)
                                if best is None or ratio < best[0]:
                                    best = (ratio,slots,sizes,i,g)
    print("rank",r,"tests at B<s, B=s, B>s",[regimes[j] for j in (-1,0,1)],
          "histogram (zero multiplicity, residual degree, square-free degree, variations)",dict(shapes),
          "minimum normalized Newton ratio and witness",best,flush=True)
print("completed",total,flush=True)
```
