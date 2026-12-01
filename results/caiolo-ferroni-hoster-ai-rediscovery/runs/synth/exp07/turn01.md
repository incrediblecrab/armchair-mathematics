```python
from functools import cache
from collections import defaultdict
from math import comb, prod
import sympy as sp

x = sp.Symbol("x")

@cache
def B(n, k, t):
    # k unlabelled nonempty leaf blocks, with t choices for each leftover leaf.
    if n < 0 or k < 0 or k > n:
        return 0
    if n == 0:
        return 1
    return (t+k)*B(n-1,k,t) + B(n-1,k-1,t)

def field_spokes(N, q):
    @cache
    def H(h, l, uv, ab, tipped):
        # uv and ab indicate surviving missing edges on the contracted vertices.
        r = h+l-int(tipped)
        if r == 0:
            return (1,)
        transitions = defaultdict(int)
        for newtip in range(int(tipped), 2):
            w = 1 if newtip else q
            for j in range(1, h+1):
                for k in range(l+1):
                    def counts(t):
                        total = B(l,k,t) - ab*B(l-2,k-1,t)
                        hole = ab*B(l-2,k-2,t)
                        return (total-hole, hole)
                    none = counts(0)
                    all_ = counts(j*w)
                    for absorbed in (0,1):
                        if j < h and uv and not absorbed:
                            continue  # Cannot merge the bare nonadjacent hubs.
                        nextuv = int(j == 2 and uv and not absorbed)
                        for hole in (0,1):
                            v = (all_[hole]-none[hole] if absorbed else none[hole])
                            if v:
                                transitions[j,k,nextuv,hole,newtip] += v*w**(h-j)
        assert transitions.pop((h,l,uv,ab,tipped)) == 1
        # F*^{-1} H* = (zeta^rev)^sgn, from Propositions 4.6-4.7.
        diff = [0]*(r+2)
        for state, mult in transitions.items():
            j,k,_,_,nt = state
            d = r-(j+k-nt)
            assert d > 0
            c = mult if d % 2 else -mult
            for i, a in enumerate(H(*state)):
                v = c*a
                diff[i] += v
                diff[i+d+1] -= v
        v = 0
        out = []
        for i in range(r+1):
            v += diff[i]
            out.append(v)
        out[r] += (-1)**r
        assert out.pop() == 0 and out == out[::-1] and min(out) > 0
        return tuple(out)
    result = H(2,N,1,1,0)
    H.cache_clear()
    return result

def gamma(H):
    n = len(H)-1
    a = list(H)
    g = []
    for i in range(n//2+1):
        v = a[i]
        g.append(v)
        for k in range(n-2*i+1):
            a[i+k] -= v*comb(n-2*i,k)
    assert not any(a)
    return g

def test(N,q):
    H = field_spokes(N,q)
    def choices(s):
        return prod(s-i for i in range(N))+prod(s-i for i in range(N-1))
    # Independent characteristic-polynomial check: two hub colors in the
    # same F_q coset or in distinct cosets, with the tip nonzero.
    assert H[0] == (-1)**(N+2)*(-q*choices(-q)+q*choices(-2*q))
    g = gamma(H)
    P = sp.Poly.from_list(g[::-1],x,domain=sp.ZZ)
    intervals = P.intervals()
    neg = sum(m for ((a,b),m) in intervals if b <= 0)
    sqneg = sum(1 for ((a,b),m) in intervals if b <= 0)
    print("N,q",N,q,"degree(H)",len(H)-1,"degree(gamma)",P.degree(),
          "negative gamma roots (distinct,total)",(sqneg,neg),
          "H(0)",H[0],flush=True)
    if N < 5 or neg != P.degree():
        print("H ascending",H,flush=True)
    else:
        print("gamma first/last",g[0],g[-1],flush=True)

for N,q in [(73,73),(73,79),(2,2),(4,3)]:
    test(N,q)
```
