```python
from fractions import Fraction as Q
from itertools import accumulate
from math import comb, factorial
from time import monotonic
import sympy as sp

def sign_at(g, y):
    p, q = y.numerator, y.denominator
    h = g[-1]
    if q & (q-1):
        den = 1
        for a in reversed(g[:-1]):
            den *= q
            h = h*p + a*den
    else:
        k = q.bit_length()-1
        for i, a in enumerate(reversed(g[:-1]), 1):
            h = h*p + (a << (i*k))
    return (h > 0) - (h < 0)

def isolate(g):
    d = len(g)-1
    exps = [a.bit_length()-b.bit_length() for a,b in zip(g,g[1:])]
    for k in range(7):
        intervals = []
        prev, s = Q(0), 1
        for e in range(min(exps)-2, max(exps)+3):
            unit = Q(1 << max(0,e-k), 1 << max(0,k-e))
            for j in range(1 << k, 2 << k):
                y = -j*unit
                sy = sign_at(g,y)
                if sy == 0:
                    intervals.append((y,y))
                elif s*sy < 0:
                    intervals.append((y,prev))
                prev,s = y,sy
        if len(intervals) == d:
            return intervals[::-1]
    P = sp.Poly.from_list(list(reversed(g)),sp.Symbol("t"),domain=sp.ZZ)
    I = P.intervals(eps=sp.Rational(1,2**128))
    if len(I) != d or any(m != 1 or h >= 0 for (l,h),m in I):
        raise ValueError(("individual profile: exact isolation",g,I))
    return [(Q(l),Q(h)) for (l,h),m in I]

def refine(g, I, steps):
    out = []
    for l,h in I:
        if l < h:
            sl = sign_at(g,l)
            assert sl*sign_at(g,h) == -1
            for _ in range(steps):
                m = (l+h)/2
                sm = sign_at(g,m)
                if sm == 0:
                    l = h = m
                    break
                if sm == sl:
                    l = m
                else:
                    h = m
        out.append((l,h))
    return out

def separator(l,h):
    q = 1
    while (h-l)*q < 2:
        q <<= 1
    y = Q(round((h+l)*q/2),q)
    assert l < y < h
    return y

def certify(rows):
    d = len(rows[0][1])-1
    active = {}
    ix = 0
    while True:
        active[ix] = refine(rows[ix][1],isolate(rows[ix][1]),10)
        for _ in range(15):
            gaps = [(max(I[j][1] for I in active.values()),
                     min(I[j+1][0] for I in active.values())) for j in range(d-1)]
            if all(l < h for l,h in gaps):
                break
            for j,(l,h) in enumerate(gaps):
                if l >= h:
                    a = max(active,key=lambda a:active[a][j][0])
                    b = min(active,key=lambda b:active[b][j+1][1])
                    if active[a][j][0] > active[b][j+1][1]:
                        raise ValueError(("incompatible",j,rows[a],active[a][j],
                                          rows[b],active[b][j+1]))
            active = {i:refine(rows[i][1],I,14) for i,I in active.items()}
        else:
            raise ValueError(("unresolved root contact",gaps))
        ys = [separator(l,h) for l,h in gaps]
        ix = next((i for i,(_,g) in enumerate(rows)
                   if any(sign_at(g,y) != (-1)**(d-1-j) for j,y in enumerate(ys))),None)
        if ix is None:
            return ys, len(active)
        assert ix not in active

def batch(lo,hi):
    m = hi-5
    C = [[comb(i,j) for j in range(i+1)] for i in range(hi+1)]
    f = [factorial(i) for i in range(hi+1)]
    wb = (f[hi].bit_length()+hi+8)//8
    K = 8*wb
    mask = (1 << K)-1
    mult = {a:[0 if l < a else a*f[l-1]//f[l-a] for l in range(hi+1)]
            for a in (2,3,4,5)}
    rows = {n:[] for n in range(lo,hi+1)}

    # P[i]=(-1)^i s_i! times the profile's prefix contribution to A^{-1}.
    # Reuse the entire prefix until the rank of the next exceptional layer.
    def step(P,b,s,j,z,final):
        n = s[j-1]+z
        cn = C[n]
        ways, acc = 1, 0
        for i in range(j-1,-1,-1):
            a = z if i == j-1 else b[i]
            if a != 1:
                ways *= mult[a][n-s[i]]
            v = P[i]*(cn[s[i]]*ways)
            acc += v - (v << ((j-i+1-final)*K))
        h,rem = divmod(acc,mask)
        assert rem == 0
        return h

    def extend(b,parent,start):
        s = [0,*accumulate(b)]
        P = parent[:start]
        for j in range(start,m+1):
            P.append(step(P,b,s,j,b[j-1],False))
        return P,s

    def record(b,P,s,lastpos,z,tag):
        for n in range(max(lo,lastpos+5),hi+1):
            r = n-4
            H = (-1)**r * step(P,b,s,r,z,True)
            assert s[r-1]+z == n
            raw = H.to_bytes(r*wb,"little")
            h = [int.from_bytes(raw[i:i+wb],"little") for i in range(0,len(raw),wb)]
            assert h == h[::-1]
            d = (r-1)//2
            g = h[:d+1]
            for i in range(d):
                a,cr = g[i],C[r-1-2*i]
                for k in range(1,d-i+1):
                    g[i+k] -= a*cr[k]
            assert min(g) > 0 and sum(g) <= f[n]
            if z == 5:
                assert g[0] == 120*C[n-1][4]
            rows[n].append((tag,tuple(g)))

    ones = [1]*m
    base,s0 = extend(ones,[1],1)
    record(ones,base,s0,0,5,(5,))
    for i in range(1,m+1):
        b = ones.copy()
        for a,z in ((3,3),(2,4)):
            b[i-1] = a
            P,s = extend(b,base,i)
            record(b,P,s,i,z,(z,i))
        for j in range(i+1,m+1):
            b[j-1] = 2
            P2,s2 = extend(b,P,j)
            record(b,P2,s2,j,3,(3,i,j))
            b[j-1] = 1
    return rows

start = monotonic()
total = 54720
# Short batches limit memory; no prefix table grows with the number of pairs.
for lo in range(73,129,6):
    hi = min(lo+5,128)
    tick = monotonic()
    rows = batch(lo,hi)
    for n in range(lo,hi+1):
        rr = rows.pop(n)
        assert len(rr) == comb(n-3,2)
        try:
            ys,active = certify(rr)
        except ValueError as e:
            print("STOP n",n,e,flush=True)
            raise
        total += len(rr)
        print("PASS",n,"degree",(n-5)//2,"profiles",len(rr),"isolated",active,
              "cumulative",total,"seconds",round(monotonic()-start,1),flush=True)
        if n in (96,112,128):
            print("separators",n,tuple(map(str,ys)),flush=True)
    elapsed = monotonic()-start
    if elapsed + 1.6*(monotonic()-tick) > 250:
        break
```
