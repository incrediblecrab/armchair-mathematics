```python
from functools import cache
from math import comb
from fractions import Fraction
from collections import Counter

def gamma(f):
    h = list(f)
    for bit in (1, 2, 4, 8, 16):
        for m in range(32):
            if m & bit:
                h[m] -= h[m ^ bit]
    return tuple(sum(h[31 ^ s] for s in range(16)
                     if not (s & (s << 1)) and s.bit_count() == i)
                 for i in range(3))

def mul(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i+j] += a*b
    return out

def theorem41(f):
    # Expand each interval Mobius number into its alternating sum over
    # refinements. U records the positive internal pivots in Theorem 4.1.
    H = [0]*6
    for U in range(32):
        ranks = [r for r in range(1,6) if U & (1 << (r-1))] + [6]
        w = [1]*ranks[0]  # c0 may also be bottom: 1 + W_first
        for a,b in zip(ranks, ranks[1:]):
            w = mul(w, [0] + [1]*(b-a-1))
        v = sum((-1)**(T.bit_count()+1)*f[T] for T in range(32)
                if (T & U) == U)
        for i, x in enumerate(w):
            H[i] += v*x
    return tuple(H)

def Hgamma(g):
    return tuple(sum(g[i]*comb(5-2*i, h-i) for i in range(3)
                     if 0 <= h-i <= 5-2*i) for h in range(6))

def disc(g):
    a,b,c = g
    return b*b-4*a*c

def shifted(g, d, k):
    return tuple(a+k*b for a,b in zip(g,d))

def near(num, den, K):
    if not den:
        return set()
    k = num//den
    return {i for i in (k,k+1) if 0 <= i <= K}

def run(q):
    @cache
    def gauss(n, i):
        if not 0 <= i <= n:
            return 0
        if i == 0 or i == n:
            return 1
        return gauss(n-1,i-1) + q**i*gauss(n-1,i)

    @cache
    def flag(d, e, punct, mask):
        if not mask:
            return 1
        r = mask.bit_length()
        lower = mask ^ (1 << (r-1))
        total = 0
        for i in range(max(0,r-e), min(d,r)+1):
            h = r-i
            n = gauss(d,i)
            through = gauss(d-1,i-1) if punct else 0
            ways = (n-through)*flag(i,h,False,lower)
            if through and i != 1:
                ways += through*flag(i,h,True,lower)
            total += comb(e,h)*ways
        return total

    def flags(j):
        return tuple(flag(6,j,True,m) for m in range(32))

    df = tuple(0 if not m & 16 else
               flag(3,3,False,m^16) - (q*q+q+1)*flag(2,3,False,m^16)
               - 3*flag(3,2,False,m^16) for m in range(32))
    delta = gamma(df)
    A,B,C = delta
    assert A == -q**3 and theorem41(df) == Hgamma(delta)

    # Every flag uses at most five distinct free points; the j-dependence
    # is exactly a linear combination of binom(j,h), 0 <= h <= 5.
    row = [gamma(flags(j)) for j in range(6)]
    basis = []
    while row:
        basis.append(row[0])
        row = [tuple(y-x for x,y in zip(v,w)) for v,w in zip(row,row[1:])]
    def base(j):
        return tuple(sum(comb(j,h)*v[i] for h,v in enumerate(basis))
                     for i in range(3))
    assert base(8) == gamma(flags(8))
    J = (range(3,q**3+1) if q <= 11 else
         [u*q**3//16 for u in range(1,17)])
    best = closest = witness = None
    counts = Counter()
    for j in J:
        K = q**6*comb(j,3)
        g = base(j)
        a,b,c = g
        assert min(*g,*shifted(g,delta,K)) > 0
        Q = disc(delta)
        L = 2*b*B-4*(a*C+c*A)
        ks = {0,K}
        if Q > 0:
            ks |= near(-L,2*Q,K)
        D,k = min((disc(shifted(g,delta,k)),k) for k in ks)
        counts["zero" if k == 0 else "full" if k == K else "interior"] += 1
        best = min(best,(D,j,k,K)) if best else (D,j,k,K)
        if D < 0 and witness is None:
            witness = j,k,K
        # Independently minimize the scale-free collision ratio b^2/(4ac).
        s = A*c+C*a
        rk = {0,K} | near(b*s-2*B*a*c, B*s-2*b*A*C, K)
        for i in rk:
            ai,bi,ci = shifted(g,delta,i)
            rec = (Fraction(bi*bi,4*ai*ci),j,i,K)
            if closest is None or rec < closest:
                closest = rec
    _,j,k,K = best
    if witness:
        j,k,K = witness
    direct = tuple(x+k*y for x,y in zip(flags(j),df))
    G = shifted(base(j),delta,k)
    H = theorem41(direct)
    assert gamma(direct) == G and H == Hgamma(G)
    print("q",q,"profiles",len(J),"delta",delta,"minimizer counts",dict(counts))
    print("min (D,j,k,K)",best)
    print("closest (b^2/(4ac),j,k,K)",closest)
    print("4.1 check (j,k,G,H,D)",j,k,G,H,disc(G))

for q in (2,3,5,11,31,127):
    run(q)
```
