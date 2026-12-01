```python
from itertools import combinations
from functools import cache
from fractions import Fraction
from math import comb
from collections import Counter
import sympy as sp

t = sp.Symbol("t")
Q = 10**65
SCALE = 10**9

@cache
def euler(d):
    if d == 0:
        return (1,)
    p = euler(d-1)
    return tuple((j+1)*(p[j] if j < len(p) else 0)
                 + (d-j)*(p[j-1] if j else 0) for j in range(d))

@cache
def boolean_F(d):
    a = [1] + [0]*d
    for j in range(1, d+1):
        for i, v in enumerate(euler(j)):
            a[i+1] += comb(d, j)*v
    return tuple(a)

def gamma(H):
    D = len(H)-1
    a = list(H)
    p = []
    for j in range(D//2+1):
        v = a[j]
        p.append(v)
        for i in range(D-2*j+1):
            a[j+i] -= v*comb(D-2*j, i)
    assert not any(a)
    return tuple(p)

def expand_gamma(p, D):
    H = [0]*(D+1)
    for j, v in enumerate(p):
        for i in range(D-2*j+1):
            H[i+j] += v*comb(D-2*j, i)
    return H

def uniform(r, n):
    H = [comb(n-1, r-1)] + [0]*(r-1)
    for j in range(r-1):
        w = comb(n, j)*comb(n-j-1, r-j-1)
        for i, v in enumerate(euler(j)):
            for s in range(1, r-j):
                H[i+s] += w*v
    return gamma(H)

def one_line(n, m):
    bmax = n-m
    def rk(a, b):
        return a+b-3+min(3, min(2, m-a)+bmax-b)
    flats = {}
    for a in range(m+1):
        for b in range(bmax+1):
            z = rk(a, b)
            if a < m and rk(a+1, b) == z:
                continue
            if b < bmax and rk(a, b+1) == z:
                continue
            if z == a+b:
                F = boolean_F(z)
            else:
                diff = [0]*(z+2)
                for (c, d), (y, G) in flats.items():
                    if c > a or d > b:
                        continue
                    s = z-y
                    assert s > 0
                    w = (-1 if s%2 == 0 else 1)*comb(a,c)*comb(b,d)
                    for i, v in enumerate(G):
                        diff[i] += w*v
                        diff[i+s+1] -= w*v
                F = []
                acc = 0
                for v in diff[:-1]:
                    acc += v
                    F.append(acc)
            flats[a,b] = z, F
    r = n-3
    H = [0]*(r+1)
    for (a,b), (y,F) in flats.items():
        s = r-y
        w = (-1)**s*comb(m,a)*comb(bmax,b)
        for i,v in enumerate(F):
            H[s+i] += w*v
    assert H.pop() == 0
    return gamma(H)

@cache
def histograms(k):
    pairs = list(combinations(range(k),2))
    blocks = []
    for s in range(3,k+1):
        for B in combinations(range(k),s):
            mask = sum(1 << pairs.index(p) for p in combinations(B,2))
            blocks.append((B, mask))
    reps = {}
    def go(start, used, lines):
        free = [p for i,p in enumerate(pairs) if not used >> i & 1]
        h = [0]*(k-1)  # coordinates h_3,...,h_{k+1}
        for B,attached in lines:
            h[len(B)+attached-3] += 1
        for j in range(len(free)+1):
            reps.setdefault(tuple(h), lines + tuple((p,1) for p in free[:j]))
            h[0] += 1
        for i in range(start,len(blocks)):
            B,mask = blocks[i]
            if not used & mask:
                for a in (0,1):
                    go(i+1, used|mask, lines+((B,a),))
    go(0,0,())
    return reps

def isolators(A):
    f = sp.Poly.from_list(A[::-1],t,domain=sp.ZZ)
    iso = f.intervals(eps=sp.Rational(1,10**70))
    assert len(iso) == f.degree()
    bounds = []
    for (a,b),mult in reversed(iso):
        l, h = int(sp.floor(-b*Q)), int(sp.ceiling(-a*Q))
        assert mult == 1 and 0 < l <= h
        assert not bounds or bounds[-1][1] < l
        bounds.append((l,h))
    return bounds

def run(n):
    r, D = n-3, n-4
    g = D//2
    U, A = uniform(r,n), gamma(euler(r))
    assert one_line(n,2) == U
    C = {m:tuple(v-u for v,u in zip(one_line(n,m),U))
         for m in set(range(3,8)) | set(range(n-6,n-1))}
    assert C[3] == tuple(-v for v in A)
    control = tuple(u+l+c for u,l,c in zip(U,C[n-2],C[3]))
    assert control == tuple(u-a for u,a in zip(uniform(r,n-1),A))

    bounds = isolators(A)
    weights = []
    for i,(l,h) in enumerate(bounds):
        ends = []
        for j in range(g+1):
            s = (-1)**(i+j)*Q**(g-j)
            ends.append(tuple(sorted((s*l**j,s*h**j))))
        weights.append(ends)

    def signed_box(p,i):
        lo = hi = 0
        for c,(a,b) in zip(p,weights[i]):
            if c < 0:
                a,b = b,a
            lo += c*a
            hi += c*b
        return lo,hi

    ub = [signed_box(U,i) for i in range(g)]
    cb = [signed_box(control,i) for i in range(g)]
    assert all(lo > 0 for lo,hi in ub+cb)

    def ratios(boxes):
        return [(Fraction(a,d),Fraction(b,c)) for (a,b),(c,d) in zip(boxes,ub)]
    def min_floor(entries):
        a,b = min(v[0] for v in entries), min(v[1] for v in entries)
        return a*SCALE//1, b*SCALE//1
    cr = ratios(cb)
    print("n, Eulerian degree, control floor brackets, minimizing separators:",
          n,g,min_floor(cr),[i+1 for i,(a,b) in enumerate(cr) if a <= min(v[1] for v in cr)],flush=True)
    for k in range(3,7):
        reps = histograms(k)
        rows = {}
        lost = []
        minlead = None
        strict_vs_control = 0
        for h, rep in reps.items():
            P = tuple(U[j]+C[n-k][j]+sum(v*C[m][j] for m,v in enumerate(h,3))
                      for j in range(g+1))
            assert all(v > 0 for v in P)
            minlead = P[-1] if minlead is None else min(minlead,P[-1])
            boxes = [signed_box(P,i) for i in range(g)]
            strict_vs_control += sum(a>d for (a,b),(c,d) in zip(boxes,cb))
            bad = [i+1 for i,(a,b) in enumerate(boxes) if a <= 0]
            if bad:
                lost.append(h)
                f = sp.Poly.from_list(P[::-1],t,domain=sp.ZZ)
                sf = f.sqf_part()
                actual = [tuple(range(n-k))]
                attach = 0
                for B,flag in rep:
                    actual.append(tuple(n-k+x for x in B)+((attach,) if flag else ()))
                    attach += flag
                print("LOST",n,k,h,"cuts",bad,"lines",actual,"H ascending",expand_gamma(P,D),
                      "negative Sturm count / square-free degree",sf.count_roots(-sp.oo,0),sf.degree(),flush=True)
            else:
                # h_3 disappears at every separator, so intersect enclosures for ties.
                rs = ratios(boxes)
                sig = h[1:]
                if sig in rows:
                    rs = [(max(a,c),min(b,d)) for (a,b),(c,d) in zip(rows[sig],rs)]
                    assert all(a <= b for a,b in rs)
                rows[sig] = rs
        if lost:
            print("slice",n,k,"lost histograms",len(lost),"of",len(reps),flush=True)
            continue
        winners = []
        for i in range(g):
            upper = min(v[i][1] for v in rows.values())
            winners.append(tuple(h for h,v in rows.items() if v[i][0] <= upper))
        allrat = [v for row in rows.values() for v in row]
        ceiling = min(b for a,b in allrat)
        argmin = [(i+1,sig) for sig,row in rows.items() for i,(a,b) in enumerate(row) if a<=ceiling]
        print("k",k,"hist",len(reps),"mod triples",len(rows),"strict signs",len(reps)*g,
              "strictly above control",strict_vs_control,"R floor brackets",min_floor(allrat),
              "argmin (separator, h4+)",argmin,"pointwise winning profiles / counts",
              dict(Counter(winners)),"min leading gamma",minlead,flush=True)

for n in (25,32,40):
    run(n)
```
