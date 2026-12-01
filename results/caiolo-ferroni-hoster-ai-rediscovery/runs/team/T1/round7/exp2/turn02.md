```python
from math import comb
from fractions import Fraction
import sympy as sp

def flag_gamma(n, h):
    # A dual flat is the complement of a cyclic set of N_h.
    q, r = n-h, n-3
    flats = {}
    for a in range(h+1):
        for b in range(q+1):
            u, v = h-a, q-b
            if u+v == 0:
                cr = 0
            elif v == 0 and u >= 3:
                cr = 2
            elif u+v >= 4 and v >= 2:
                cr = 3
            else:
                continue
            k = a+b+cr-3
            if not k:
                continue
            # f[mask] counts chains in the open lower interval with these ranks.
            f = [1] + [0]*((1 << (k-1))-1)
            for (i,j),(s,counts) in flats.items():
                if i > a or j > b:
                    continue
                offset = 1 << (s-1)
                weight = comb(a,i)*comb(b,j)
                for m,z in enumerate(counts):
                    f[offset+m] += weight*z
            flats[a,b] = k,f
    k,f = flats[h,q]
    assert k == r
    total = f[-1]
    for i in range(r-1):
        bit = 1 << i
        for m in range(len(f)):
            if m & bit:
                f[m] -= f[m ^ bit]
    assert min(f) >= 0 and sum(f) == total
    G = [0]*((r-1)//2+1)
    for s in range(1 << (r-2)):
        if not (s & (s << 1)):
            G[s.bit_count()] += f[(len(f)-1) ^ s]
    assert G[0] == comb(n-1,3)-comb(h,3)
    return tuple(G)

def direct_H(n, lines):
    E = (1 << n)-1
    masks = [sum(1 << i for i in L) for L in lines]
    assert all((L & K).bit_count() <= 1 for i,L in enumerate(masks) for K in masks[:i])
    def rkN(s):
        return min(s.bit_count(), 2 if any((s & L) == s for L in masks) else 3)
    r = n-3
    ranks = [s.bit_count()+rkN(E ^ s)-3 for s in range(E+1)]
    flats = [s for s in range(E+1) if all(ranks[s|b]>ranks[s] for i in range(n)
             if not (s & (b := 1 << i)))]
    F = {0:[1]}
    for s in flats[1:]:
        k = ranks[s]
        p = [0]*(k+1)
        w = (s-1) & s
        while True:
            if w in F:
                d = k-ranks[w]
                for i,z in enumerate(F[w]):
                    for j in range(d+1):
                        p[i+j] -= (-1)**d*z
            if not w:
                break
            w = (w-1) & s
        F[s] = p
    H = [0]*(r+1)
    for w,p in F.items():
        d = r-ranks[w]
        for i,z in enumerate(p):
            H[i+d] += (-1)**d*z
    assert H.pop() == 0 and H == H[::-1]
    return tuple(H)

def expand(g, m):
    H = [0]*(m+1)
    for j,z in enumerate(g):
        for i in range(m-2*j+1):
            H[i+j] += z*comb(m-2*j,i)
    return tuple(H)

def ev(p,y):
    a,b = y.numerator,y.denominator
    return sum(z*(-a)**i*b**(len(p)-1-i) for i,z in enumerate(p))

denoms = {10:(8,1),11:(16,2),12:(32,4,1),13:(32,8,1),
          14:(64,16,4,1),15:(128,16,4,1),16:(128,32,8,2,1)}
x = sp.Symbol("y")
for n in range(10,17):
    hs = tuple(range(3,n-2))
    base = flag_gamma(n,2)
    d,B = len(base)-1,comb(n,2)
    rows = {h:tuple(a-b for a,b in zip(flag_gamma(n,h),base)) for h in hs}
    cuts = tuple(Fraction(1,q) for q in denoms[n])
    assert len(cuts) == d-1
    def margins(p):
        return (p[0],) + tuple((-1)**j*ev(p,y) for j,y in enumerate(cuts,1)) + (p[-1],)
    def histograms(h, rem, p, eligible):
        if h == 2:
            if eligible:
                yield p
            return
        c = comb(h,2)
        for j in range(rem//c+1):
            yield from histograms(h-1,rem-c*j,p,eligible or (h>=4 and j>0))
            p = tuple(a+b for a,b in zip(p,rows[h]))
    count, seen, mins = 0,set(),None
    for p in histograms(n-3,B,base,False):
        count += 1
        seen.add(p)
        m = margins(p)
        mins = m if mins is None else tuple(map(min,mins,m))
    assert min(mins)>0
    print(n, "eligible histograms, distinct G:",count,len(seen),
          "min(g0), min(all signed scaled interior values), min(gd):",
          (mins[0],min(mins[1:-1]),mins[-1]), flush=True)
    if n == 10:
        lines = [(0,1,2,3,4),(0,5,6,7),(1,5,8),(2,6,8),(3,7,9),(4,8,9)]
        g = tuple(v+sum(rows[len(L)][i] for L in lines) for i,v in enumerate(base))
        H = direct_H(10,lines)
        assert H == expand(g,n-4)
        print("mixed-line direct check G,H:",g,H)
    if n >= 15:
        # Distinguish an inadequate cut grid from a genuine obstruction
        # to common cuts for the larger continuous pair-budget simplex.
        brackets = {}
        for h in (2,)+hs:
            c = comb(h,2)
            v = base if h==2 else tuple(c*b+B*z for b,z in zip(base,rows[h]))
            P = sp.Poly.from_list([(-1)**i*v[i] for i in range(d,-1,-1)],x)
            iv = P.intervals(eps=sp.Rational(1,2**32))
            if len(iv) != d or any(l<=0 or mult!=1 for (l,u),mult in iv):
                print(" continuous vertex h",h,"degree",d,"Sturm positive y roots",
                      P.count_roots(0,sp.oo),"all real",P.count_roots(-sp.oo,sp.oo))
            else:
                brackets[h] = [ab for ab,mult in iv]
        if len(brackets) == len(hs)+1:
            result = []
            for j in range(d-1):
                lo = max(b[j][1] for b in brackets.values())
                hi = min(b[j+1][0] for b in brackets.values())
                if lo < hi:
                    for q in range(1,100001):
                        p = int(lo*q)+1
                        if p < q*hi:
                            result.append(str(Fraction(p,q)))
                            break
                    else:
                        result.append(str((lo+hi)/2))
                else:
                    h1 = max(brackets,key=lambda h: brackets[h][j][0])
                    h2 = min(brackets,key=lambda h: brackets[h][j+1][1])
                    assert brackets[h1][j][0] > brackets[h2][j+1][1]
                    result.append(("no gap",h1,h2))
            print(" continuous common separators by position:",result)
```
