```python
from math import comb, prod
from collections import Counter
import sympy as sp

def gamma(n,h,c):
    m = comb(n,6)-comb(h,6)-7*c
    assert m >= 0
    beta = []
    for mask in range(64):
        ranks = [j for j in range(1,6) if mask & (1 << (j-1))]
        j = ranks[-1] if ranks else 0
        count = (comb(h,j)+c*comb(7,j)+m*comb(6,j)) if mask & 32 else comb(n,j)
        beta.append(count*prod(comb(b,a) for a,b in zip(ranks,ranks[1:])))
    for bit in (1,2,4,8,16,32):
        for mask in range(64):
            if mask & bit:
                beta[mask] -= beta[mask ^ bit]
    g = [0]*4
    for s in range(32):
        if not s & (s << 1):
            g[s.bit_count()] += beta[63 ^ s]
    assert g[0] == comb(n-1,6)-comb(h-1,6)-c
    return tuple(g)

def disc(g):
    d,b,a,l = g
    return a*a*b*b-4*l*b**3-4*a**3*d-27*l*l*d*d+18*l*a*b*d

def margins(g):
    d,b,a,l = g
    return (l,d-b+a-l,-1000*d+100*b-10*a+l,d)

z = sp.Symbol("c")
pairs = triples = positive = 0
locations, critical = Counter(), Counter()
slopes = set()
best = mins = coeffmins = largest = None
for n in range(10,33):
    dp = [[[int(k==0 and s==0) for s in range(n)] for k in range(8)]]
    for i in range(n):
        p = dp[-1]
        dp.append([p[0]] + [[p[k][s]+p[k-1][(s-i)%n] for s in range(n)]
                              for k in range(1,8)])
    for h in range(8,n-1):
        hist = [dp[n][7][s]-dp[h][7][s]-sum(dp[h][6][(s-i)%n] for i in range(h,n))
                for s in range(n)]
        assert min(hist)>=0 and sum(hist)==comb(n,7)-comb(h,7)-(n-h)*comb(h,6)
        C = max(hist)
        residue = hist.index(C)
        entry = (C,n,h,residue)
        largest = entry if largest is None else max(largest,entry)
        g0 = gamma(n,h,0)
        slope = tuple(b-a for a,b in zip(g0,gamma(n,h,1)))
        slopes.add(slope)
        def at(k):
            return tuple(a+k*b for a,b in zip(g0,slope))
        assert at(C)==gamma(n,h,C)
        for g in (g0,at(C)):
            v = margins(g)
            mins = v if mins is None else tuple(map(min,mins,v))
            coeffmins = g if coeffmins is None else tuple(map(min,coeffmins,g))
        D = disc([sp.Poly.from_list([b,a],z,domain=sp.ZZ) for a,b in zip(g0,slope)])
        boxes = D.diff().intervals(inf=0,sup=C,eps=sp.Rational(1,4))
        critical[len(boxes)] += 1
        cand = {0,C}
        for (lo,hi), mult in boxes:
            cand.update(range(max(0,int(sp.floor(lo))),min(C,int(sp.ceiling(hi)))+1))
        value,k = min((disc(at(k)),k) for k in cand)
        assert value==D.eval(k)
        locations["C" if k==C else "0" if k==0 else "interior"] += 1
        pairs += 1
        triples += C+1
        positive += value>0
        row = (value,n,h,k,C,residue)
        if best is None or row<best:
            best = row
            detail = (g0,slope,at(k),tuple(reversed(D.all_coeffs())))

print("pairs, triples, positive minima:",pairs,triples,positive)
print("minimizers, derivative root counts:",dict(locations),dict(critical))
print("minimum (D,N,h,c,C,residue):",best)
print("gamma(0), slope, minimizing gamma, D coefficients constant first:",detail)
print("all slopes:",slopes)
print("coefficient minima:",coeffmins)
print("minima for leading, Gamma(-1), -1000 Gamma(-1/10), constant:",mins)
print("largest (C,N,h,residue):",largest)
```
