```python
from math import comb, prod

def flag_gamma(n, h, c):
    m = comb(n, 6) - comb(h, 6) - 7*c
    assert m >= 0
    beta = []
    for mask in range(64):
        ranks = [j for j in range(1, 6) if mask & (1 << (j-1))]
        j = ranks[-1] if ranks else 0
        count = (comb(h, j) + c*comb(7, j) + m*comb(6, j)
                 if mask & 32 else comb(n, j))
        beta.append(count * prod(comb(b, a) for a, b in zip(ranks, ranks[1:])))
    for bit in (1, 2, 4, 8, 16, 32):
        for mask in range(64):
            if bit & mask:
                beta[mask] -= beta[mask ^ bit]
    return tuple(sum(beta[63 ^ s] for s in range(32)
                     if s.bit_count() == j and not s & (s << 1))
                 for j in range(4))

def disc(g):
    d,b,a,l = g
    return a*a*b*b - 4*l*b**3 - 4*d*a**3 - 27*d*d*l*l + 18*d*b*a*l

signmin = qmin = None
best = None
pairs = triples = 0
for n in range(10, 33):
    dp = [[[int(k == s == 0) for s in range(n)] for k in range(8)]]
    for v in range(n):
        old = dp[-1]
        dp.append([old[0]] + [[old[k][s] + old[k-1][(s-v) % n] for s in range(n)]
                              for k in range(1, 8)])
    for h in range(8, n-1):
        hist = [dp[n][7][s]-dp[h][7][s]-sum(dp[h][6][(s-v) % n] for v in range(h,n))
                for s in range(n)]
        C = max(hist)
        g0, gC = flag_gamma(n,h,0), flag_gamma(n,h,C)
        slope = tuple(b-a for a,b in zip(g0,flag_gamma(n,h,1)))
        assert slope == (-1,-114,-720,-272)
        assert tuple(a+C*b for a,b in zip(g0,slope)) == gC
        for d,b,a,l in (g0,gC):
            v = (l, d-b+a-l, -22**3*d+22**2*b-22*a+l, d)
            signmin = v if signmin is None else tuple(map(min,signmin,v))
        vals = [disc(tuple(a-u*b for a,b in zip(gC,slope))) for u in range(5)]
        dif = []
        while vals:
            dif.append(vals[0])
            vals = [b-a for a,b in zip(vals, vals[1:])]
        a,b,d,e,f = dif
        q24 = (24*a,24*b-12*d+8*e-6*f,12*d-12*e+11*f,4*e-6*f,f)
        assert all(v % 24 == 0 for v in q24)
        q = tuple(v//24 for v in q24)
        assert sum(v*C**j for j,v in enumerate(q)) == disc(g0)
        qmin = q if qmin is None else tuple(map(min,qmin,q))
        row = (q[0],n,h,C,hist.index(C),gC)
        best = row if best is None else min(best,row)
        pairs += 1
        triples += C+1
print("pairs, triples:",pairs,triples)
print("endpoint minima of (g3, Gamma(-1), -22^3 Gamma(-1/22), g0):",signmin)
print("componentwise minima of coefficients of Disc(Gamma_{C-u}), constant first:",qmin)
print("minimum (disc,N,h,C,residue,gamma at C):",best)
```
