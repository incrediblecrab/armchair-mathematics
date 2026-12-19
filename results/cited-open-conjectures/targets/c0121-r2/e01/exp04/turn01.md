```python
from math import comb
from fractions import Fraction
from collections import Counter
import sympy as sp

a,b,c,d,e,f = xs = sp.symbols("a b c d e f")
U = (a*f+b+c)*(d+f) + c*(b+c)*e
V = f*(a+c)*d + b*d + c*b*(e+f)
terms = sp.Poly(U*V, *xs).sq​r().terms() if False else (sp.Poly(U*V, *xs)**2).terms()

# Pack (A,k,B,E) for fast exact coefficient lookups. Radix 128 exceeds
# the whole coordinate range, including the small convolution offsets.
def pack(A,k,B,E):
    return ((A*128+k)*128+B)*128+E

K = [Counter() for _ in range(3)]
for (A,B,C,D,E,F), v in terms:
    if -2*A-B-C+E+F != -2:
        continue
    i = A+B+C+D-6
    assert 0 <= i <= 2
    K[i][pack(-A,4-A-B-C,2-B,-E)] += int(v)
K = [tuple(row.items()) for row in K]
print("kernel sizes:", [len(row) for row in K], flush=True)

def scan(m):
    p = {}
    for A in range(m+1):
        n = m-A
        for k in range(n+1):
            t = comb(m,A)*comb(n,k)
            for B in range(n+1):
                u = t*comb(n,B)
                base = pack(A,k,B,0)
                for E in range(k+1):
                    p[base+E] = u*comb(k,E)
    get = p.get
    best = first_lc = first_valley = None
    lc = valleys = 0
    for z in p:
        h0,h1,h2 = (sum(v*get(z+s,0) for s,v in row) for row in K)
        assert min(h0,h1,h2) > 0
        num,den = h1*h1,h0*h2
        newbest = best is None or num*best[1] < den*best[0]
        if newbest or (num < den and first_lc is None) or (h1 < min(h0,h2) and first_valley is None):
            A,k,B,E = (z//128**i % 128 for i in (3,2,1,0))
            w = (A,B,m+k-A-B,m-k,E,A+k-E)
            cert = (m,w,(h0,h1,h2))
            if newbest:
                best = (num,den,cert)
            if num < den and first_lc is None:
                first_lc = cert
            if h1 < min(h0,h2) and first_valley is None:
                first_valley = cert
        lc += num < den
        valleys += h1 < min(h0,h2)
    return len(p), lc, valleys, Fraction(best[0],best[1]), best[2], first_lc, first_valley

total = 0
for m in [*range(25),32]:
    count, lc, valleys, ratio, worst, first_lc, first_valley = scan(m)
    total += count
    if m in (0,1,2,4,8,12,16,20,24,32) or lc:
        print("m, slices, LC failures, valleys, min ratio, minimizer:",
              m,count,lc,valleys,ratio,worst,flush=True)
    if first_lc:
        print("first LC failure:",first_lc,flush=True)
    if first_valley:
        print("first strict valley:",first_valley,flush=True)
        break
print("total slices tested:",total)
```
