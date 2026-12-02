```python
from collections import Counter
from itertools import product
from math import isqrt, lcm
from fractions import Fraction
from functools import lru_cache

P = 16
KS = (2, 3, 8, 73, 10**9 + 7)
S = lcm(*range(1, 2*P + 1)) * 10**24

@lru_cache(None)
def weight(q):
    h = isqrt(S*S // q)
    return h, h + (h*h*q != S*S)

def endpoints(p, a, b, s):
    L, U = [], []
    for i in range(p):
        lo, hi = i-1, i+1
        for start, length in ((0, a), (s, b)):
            x = i - (i-start) % p
            if i <= x+length:
                lo, hi = min(lo, x), max(hi, x+length)
        L.append(lo)
        U.append(hi)
    return tuple(L), tuple(U)

def compose(F, X, p):
    return [v - v%p + F[v%p] for v in X]

def powers(F, p, bits):
    out = [F]
    for _ in range(1, bits):
        out.append(compose(out[-1], out[-1], p))
    return out

def apply(F, p, r):
    X = list(range(p))
    while r:
        j = (r & -r).bit_length()-1
        X = compose(F[j], X, p)
        r &= r-1
    return X

def widths(LL, UU, p, r):
    return [u-l for l,u in zip(apply(LL,p,r), apply(UU,p,r))]

def radius(LL, UU, p, n):
    lo, hi = 0, n//2
    while lo < hi:
        mid = (lo+hi)//2
        if max(widths(LL,UU,p,mid)) >= n-1:
            hi = mid
        else:
            lo = mid+1
    return lo

def scan():
    count = distinct = equals = strict = crossing = 0
    worst_ratio = Fraction(-1)
    best = {}
    for p in range(4,P+1):
        cache = {}
        for a,b,s in product(range(1,p), repeat=3):
            count += 1
            L,U = endpoints(p,a,b,s)
            key = L,U
            if key not in cache:
                distinct += 1
                d = [u-l for l,u in zip(L,U)]
                H = Counter(d[i]*d[j%p] for i in range(p)
                            for j in range(i+1,U[i]+1))
                lo = sum(c*weight(q)[0] for q,c in H.items())
                hi = sum(c*weight(q)[1] for q,c in H.items())
                bits = (max(KS)*p).bit_length()
                LL,UU = powers(L,p,bits), powers(U,p,bits)
                rad2 = radius(LL,UU,p,4*p)
                for k in KS:
                    n = 2*k*p
                    r = 2*k*lo//S
                    assert r == (2*k*hi - (hi != lo))//S
                    W = widths(LL,UU,p,r)
                    if max(W) < n-1:
                        print("COUNTEREXAMPLE", (p,a,b,s,k), "degree products per period",
                              sorted(H.items()), "floor(R)",r,"widths",W,
                              "radius",radius(LL,UU,p,n))
                        return
                cache[key] = lo,hi,rad2,sorted(H.items())
            lo,hi,rad2,H = cache[key]
            t = max(a,b)
            if t == 1:
                assert 4*lo == rad2*S == 4*hi
                equals += 1
                continue
            # Replacing each longest clique interval by its endpoint edge
            # leaves an even cycle. Each skipped vertex sees both endpoints.
            assert rad2 <= 2*(p-t+1)
            if 2*lo > (p-t+1)*S:
                strict += 1
            ratio = Fraction(p*S-2*lo, (t-1)*S)
            if ratio > worst_ratio:
                worst_ratio, ratio_ex = ratio, (p,a,b,s,H)
            cross = (s < a < s+b or s-p < 0 < s+b-p < a)
            crossing += cross
            for kind in (("chorded","proper overlap") if cross else ("chorded",)):
                lowgap = 4*lo-rad2*S
                if kind not in best or lowgap < best[kind][0]:
                    best[kind] = lowgap,(p,a,b,s,2),rad2,H
    print("labeled period tuples",count,"distinct endpoint pairs across periods",distinct,
          "k values",KS,"violations",0)
    print("cycle tuples",equals,"chorded tuples with strict all-k certificate",strict,
          "proper-overlap tuples",crossing)
    print("max certified upper bound on (p-2*R_per_period)/(max(a,b)-1):",
          worst_ratio,"attained bound at",ratio_ex)
    for kind,(g,args,r,H) in best.items():
        print(kind,"smallest certified k=2 lower gap bound",Fraction(g,S),
              "at (p,a,b,s,k)",args,"rad",r,"edge-product histogram per period",H)
scan()
```
