```python
from math import comb
from itertools import permutations
from collections import Counter

# Proposition 6.10: refined stable-descent polynomials for rank 6.
p = [[0]*4 for _ in range(6)]
for w in permutations(range(6)):
    s = sum(1 << i for i in range(5) if w[i] > w[i+1])
    if not s & (s << 1):
        p[w[0]][s.bit_count()] += 1
print("p rows:", p)
print("p(-1), -22^3 p(-1/22):",
      [(d-b+a-l, -22**3*d+22**2*b-22*a+l) for d,b,a,l in p])

def gamma(n,h,c):
    m = comb(n,6)-comb(h,6)-7*c
    # Rank 6 occurs in every complemented descent set in Theorem 4.9.
    # Subtract flags omitting the hyperplane from flags containing it.
    weights = [m + comb(h-1-i,5-i) + c*comb(6-i,5-i) - comb(n-1-i,5-i)
               for i in range(6)]
    assert min(weights) > 0
    return tuple(sum(w*row[j] for w,row in zip(weights,p)) for j in range(4))

def disc(g):
    d,b,a,l = g
    return a*a*b*b-4*l*b**3-4*d*a**3-27*d*d*l*l+18*d*b*a*l

def direct_H(n,h,c):
    # T[j] sums U_[F,E] over all rank-j flats; a hyperplane has U=-1.
    m = comb(n,6)-comb(h,6)-7*c
    T = {}
    for j in reversed(range(6)):
        v = comb(h,j)+c*comb(7,j)+m*comb(6,j)-comb(n,j)
        q = [v]*(7-j)
        for k in range(j+1,6):
            for i,a in enumerate(T[k]):
                for shift in range(k-j+1):
                    q[i+shift] -= comb(k,j)*a
        T[j] = q
    return tuple(-a for a in T[0])

def expand(g):
    return tuple(sum(g[i]*comb(6-2*i,j-i) for i in range(4) if i<=j<=6-i)
                 for j in range(7))

slope = tuple(-sum((i+1)*p[i][j] for i in range(6)) for j in range(4))
pairs = triples = positive = monotone = 0
locations = Counter()
best = biggest = None

for n in range(10,33):
    dp = [[[int(k==0 and s==0) for s in range(n)] for k in range(8)]]
    for v in range(n):
        old = dp[-1]
        dp.append([old[0]]+[[old[k][s]+old[k-1][(s-v)%n] for s in range(n)]
                               for k in range(1,8)])
    for h in range(8,n-1):
        hist = [dp[n][7][s]-dp[h][7][s]-sum(dp[h][6][(s-v)%n] for v in range(h,n))
                for s in range(n)]
        assert min(hist)>=0 and sum(hist)==comb(n,7)-comb(h,7)-(n-h)*comb(h,6)
        C = max(hist)
        residue = hist.index(C)
        biggest = max(biggest or (0,), (C,n,h,residue))
        base = gamma(n,h,0)
        def at(c):
            return tuple(a+c*b for a,b in zip(base,slope))
        assert at(C)==gamma(n,h,C)
        for c in (0,C):
            assert direct_H(n,h,c)==expand(at(c))

        # Exact power coefficients of 24*D(C-u) from forward differences.
        vals = [disc(at(C-i)) for i in range(5)]
        dif = []
        while vals:
            dif.append(vals[0])
            vals = [b-a for a,b in zip(vals,vals[1:])]
        a,b,d,e,f = dif
        q = (24*a,24*b-12*d+8*e-6*f,12*d-12*e+11*f,4*e-6*f,f)
        assert sum(v*C**j for j,v in enumerate(q))==24*disc(base)
        cand = {0,C}
        if min(q[1:])>=0 and q[1]>0:
            monotone += 1
        else:
            import sympy as sp
            u = sp.Symbol("u")
            derivative = sp.Poly(sum(j*q[j]*u**(j-1) for j in range(1,5)),u)
            if not derivative.is_zero:
                for (lo,hi),_ in derivative.intervals(inf=0,sup=C,eps=sp.Rational(1,4)):
                    cand.update(C-i for i in range(int(sp.floor(lo)),int(sp.ceiling(hi))+1)
                                if 0<=i<=C)
        D,c = min((disc(at(c)),c) for c in cand)
        pairs += 1
        triples += C+1
        positive += D>0
        locations["C" if c==C else "0" if c==0 else "interior"] += 1
        record = (D,n,h,c,C,residue)
        if best is None or record<best:
            best = record
            detail = (base,slope,at(c),direct_H(n,h,c),q)
            assert detail[3]==expand(at(c))

print("pairs, triples, positive minima, certified strictly decreasing:",pairs,triples,positive,monotone)
print("minimizers:",dict(locations),"largest (C,N,h,residue):",biggest)
print("minimum (D,N,h,c,C,residue):",best)
print("base gamma, slope, minimizing gamma, direct H, coefficients of 24*D(C-u):",detail)
```
