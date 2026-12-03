```python
from itertools import combinations
from math import comb
from fractions import Fraction
from collections import Counter
import sympy as sp

x = sp.symbols("x", integer=True)
for k, mask, caps in [(5, 4294036992, (4,12,17,18)),
                      (6, 18446177232128356384, (16,31,37,38))]:
    N = 1 << k
    selected = [I for I in range(N) if mask >> I & 1]
    inc = tuple(v-u for u,v in zip((0,)+caps, caps))
    assert tuple(sum(k-p-1 <= I.bit_count() <= p for I in selected)
                 for p in range(k//2,k+1)) == caps

    # Endpoints unavailable for structural reasons, independently of d:
    # t=0 requires s >= k-p-1; t=q requires s <= p, where s=|I|-b.
    cert = {}
    for P in range(N):
        p = P.bit_count()
        for R in range(N):
            if R & ~P: continue
            sizes = [I.bit_count() for I in selected if I&P == R]
            if all(s < k-p-1 for s in sizes):
                cert[P] = R,0
                break
            if all(s > p for s in sizes):
                cert[P] = R,1
                break
        assert P in cert
    print("k",k,"universal endpoint certificates",len(cert),
          "zero/full counts",dict(Counter(b for R,b in cert.values())))

    # Independent check on actual subsets and actual intersections at (15,6).
    d,n = 6,15
    bulk = range(k,n)
    family = [I | sum(1<<j for j in B) for I in selected
              for B in combinations(bulk,d+1-I.bit_count())]
    assert len(set(family)) == len(family) and all(A.bit_count()==d+1 for A in family)
    hist = Counter()
    for points in combinations(range(n),d+1):
        S = sum(1<<j for j in points)
        P = S & (N-1)
        R,b = cert[P]
        missing = R | ((S & ~P) if b else 0)
        trace = {A&S for A in family}
        assert missing not in trace
        hist[len(trace)] += 1
    shattered_d = next(S for pts in combinations(range(n),d)
                       if len({A & (S0:=sum(1<<j for j in pts)) for A in family}) == 1<<d
                       for S in [S0])
    print("direct size",len(family),"7-probe count",sum(hist.values()),
          "min/max trace count",min(hist),max(hist),"shattered 6-probe mask",shattered_d)

    # Expand the target's Vandermonde sum in the same shell basis B_j.
    # B_j=C(m,floor(m/2)-j), m=2d+3-k.
    m0=2*d+3-k
    target = [0]*5
    for i in range(k+1):
        r=d-i
        j=max(m0//2-r,r-(m0+1)//2,0)
        target[j]+=comb(k,i)
    gap = [a-b for a,b in zip(target,inc+(0,))]
    print("optimum coefficients",inc,"target coefficients",target,"gap coefficients",gap)
    assert min(gap)>0
    for d in (6,7,9,11,16,30):
        m=2*d+3-k
        B=[comb(m,m//2-j) for j in range(5)]
        opt=sum(n*w for n,w in zip(inc,B))
        assert opt==sum(comb(m,d+1-I.bit_count()) for I in selected)
        assert sum(n*w for n,w in zip(target,B))==comb(2*d+3,d)
        print("d",d,"max",opt,"target",comb(2*d+3,d))
    c=x+(3-k)//2
    relative=[sp.prod((c-i)/(2*x+3-k-c+i+1) for i in range(j)) for j in range(5)]
    ratio=sp.factor(sum(n*w for n,w in zip(inc,relative))/
                    sum(n*w for n,w in zip(target,relative)))
    delta=sp.factor(ratio-ratio.subs(x,x+1))
    num,den=sp.fraction(delta)
    assert all(min(sp.Poly(f.subs(x,x+6),x).all_coeffs())>0 for f in (num,den))
    print("ratio strictly decreasing from",ratio.subs(x,6),"to",sp.limit(ratio,x,sp.oo))
```
