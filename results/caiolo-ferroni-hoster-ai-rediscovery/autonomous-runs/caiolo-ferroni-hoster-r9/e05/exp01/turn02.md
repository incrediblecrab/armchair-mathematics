```python
from fractions import Fraction as F
from math import comb, prod
import sympy as sp

t = sp.Symbol("t")
zero, one, X = (sp.Poly(v, t, domain=sp.ZZ) for v in (0, 1, t))

def next_basis(P, Q):
    # P counts stable descents by first letter; Q also forbids an initial descent.
    m = len(P)
    tails, heads = [zero]*(m+1), [zero]*(m+1)
    for j in reversed(range(m)):
        tails[j] = tails[j+1] + P[j]
    for j in range(m):
        heads[j+1] = heads[j] + Q[j]
    return [tails[j] + X*heads[j] for j in range(m+1)], tails

def scaled_flag_gamma(m, n, k):
    # Ordinary flag f-vector times binom(k,m+1), including formal profiles.
    L = 1 << m
    scale = comb(k, m+1)
    ways = [1]*L
    f = [0]*(2*L)
    for s in range(L):
        j = s.bit_length()
        if s:
            u = s ^ (1 << (j-1))
            ways[s] = comb(j, u.bit_length())*ways[u]
        f[s] = scale*comb(n, j)*ways[s]
        f[L+s] = comb(n, m+1)*comb(k, j)*ways[s]
    for i in range(m+1):
        bit = 1 << i
        for s in range(2*L):
            if s & bit:
                f[s] -= f[s ^ bit]
    g = [0]*((m+1)//2+1)
    for s in range(L):
        if not (s & (s >> 1)):
            g[s.bit_count()] += f[(2*L-1) ^ s]
    return g

def falling(a, l):
    return prod(a-i for i in range(l))

def separators(P, d):
    intervals = []
    for p in P:
        iv = p.intervals(eps=sp.Rational(1, 10**22))
        assert len(iv) == p.degree() and all(e == 1 and b <= 0 for (a,b),e in iv)
        assert p.degree() in (d-1, d)
        intervals.append([(-sp.oo, -sp.oo)]*(d-p.degree()) + [ab for ab,e in iv])
    result = []
    for i in range(d-1):
        lo = max(z[i][1] for z in intervals)
        hi = min(z[i+1][0] for z in intervals)
        if lo >= hi:
            return None, (i,lo,hi)
        den = 1
        while True:
            v = (sp.floor(lo*den)+1)/sp.Integer(den)
            if v < hi:
                break
            den *= 2
        assert all((-1)**(d-1-i)*p.eval(v) > 0 for p in P)
        result.append(v)
    return tuple(result), None

P, Q = [one], [one]
checks = 0
for m in range(1, 25):
    P, Q = next_basis(P, Q)
    r, d = m+2, (m+1)//2
    if r < 7:
        continue
    if r <= 12:
        n = 2*r+1
        for k in range(r-1, n):
            W = [n*comb(n-1,m)*falling(m,l) *
                 (F(1,falling(k,l+1))-F(1,falling(n,l+1))) for l in range(m+1)]
            assert min(W) > 0
            exact = scaled_flag_gamma(m,n,k)
            for i,v in enumerate(exact):
                assert v == comb(k,m+1)*sum(w*int(p.nth(i)) for w,p in zip(W,P))
            checks += 1
    if r == 7:
        print("rank 7 basis signs, exact values at -1:", [int(p.eval(-1)) for p in P])
        print("rank 7 at -1/24, multiplied by -24^3:",
              [int(-24**3*p.eval(sp.Rational(-1,24))) for p in P])
    sep, issue = separators(P,d)
    print("rank",r,"universal strict separators:", sep if issue is None else ("unresolved",issue),
          flush=True)
print("independent flag-h versus positive-basis identities:", checks)
```
