```python
from functools import cache
from math import comb, gcd
from collections import Counter
from fractions import Fraction

def flat_table(r, k):
    # (kind, size parameter, rank); Z[i][j] counts type-i subflats of one type-j flat.
    types = sorted(
        [('B', 0, 0), ('T', r, r-1), ('N', r-1, r-1), ('E', r, r)]
        + [('P', i, i) for i in range(1, r-1)]
        + [('L', i, i+1) for i in range(1, r-1)],
        key=lambda a: a[2])
    def entry(a, b):
        u, i, _ = a
        v, j, _ = b
        if a == b or u == 'B':
            return 1
        if v == 'E':
            if u == 'P': return comb(r, i) * 2**i
            if u == 'L': return comb(r, i)
            if u == 'T': return 2**(r-1) - k
            if u == 'N': return r*k
        if u == 'P' and v in ('P', 'T', 'N'):
            return comb(j, i)
        if u == 'P' and v == 'L':
            return comb(j, i) * 2**i
        if u == 'L' and v == 'L':
            return comb(j, i)
        return 0
    return [t[2] for t in types], [[entry(a,b) for b in types] for a in types]

def gamma_pair(r):
    R = r-1
    ranks, Z = flat_table(r, 0)
    byrank = [[i for i,h in enumerate(ranks) if h == j] for j in range(r+1)]
    @cache
    def flags(j, mask):
        if not mask: return 1
        h = mask.bit_length()
        rest = mask ^ (1 << (h-1))
        return sum(Z[i][j]*flags(i, rest) for i in byrank[h] if Z[i][j])
    def increment(mask):
        if not (mask & (1 << (R-1))): return 0
        mask ^= 1 << (R-1)
        n, ways = r, r-mask.bit_length()-1
        while mask:
            h = mask.bit_length()
            ways *= comb(n, h)
            n, mask = h, mask ^ (1 << (h-1))
        return ways
    def gamma(f):
        for j in range(R):
            bit = 1 << j
            for m in range(1 << R):
                if m & bit: f[m] -= f[m ^ bit]
        g = [0]*(R//2+1)
        for s in range(1 << (R-1)):
            if not (s & (s << 1)):
                g[s.bit_count()] += f[((1 << R)-1) ^ s]
        return g
    return (gamma([flags(len(Z)-1, m) for m in range(1 << R)]),
            gamma([increment(m) for m in range(1 << R)]))

def kernel_H(r, k):
    ranks, Z = flat_table(r, k)
    n = len(Z)
    mu = [[0]*n for _ in range(n)]
    H = [[1]]
    for j in range(n):
        mu[j][j] = 1
        for i in range(j):
            mu[i][j] = -sum(mu[i][w]*Z[w][j] for w in range(i,j))
        if not j: continue
        h = [0]*ranks[j]
        for i in range(j):
            d = ranks[j]-ranks[i]
            if not d or not Z[i][j]: continue
            K = [0]*(d+1)
            for w in range(i,j+1):
                K[ranks[w]-ranks[i]] += (-1)**d * mu[i][w]*Z[w][j]
            assert sum(K) == 0
            q = 0
            for e in range(d):
                q -= K[e]  # [x^e] K/(x-1)
                for a,c in enumerate(H[i]):
                    h[a+e] += c*q
        H.append(h)
    return H[-1]

def lift(g, R):
    return [sum(c*comb(R-2*j, i-j) for j,c in enumerate(g)
                if 0 <= i-j <= R-2*j) for i in range(R+1)]

def primitive(a):
    while a and not a[-1]: a.pop()
    return [x//gcd(*a) for x in a] if a else []

def sturm(f):
    a = primitive(f[:])
    b = primitive([i*a[i] for i in range(1,len(a))])
    seq = [a]
    while b:
        seq.append(b)
        div = b if b[-1] > 0 else [-v for v in b]
        rem = a[:]
        while len(rem) >= len(div):
            shift, lc = len(rem)-len(div), rem[-1]
            rem = [v*div[-1] for v in rem]
            for i,v in enumerate(div): rem[i+shift] -= lc*v
            rem = primitive(rem)
        a,b = b,[-v for v in rem]
    return seq

def variations(values):
    signs = [v > 0 for v in values if v]
    return sum(a != b for a,b in zip(signs, signs[1:]))

def sturm_data(g):
    seq = sturm(g)
    if len(seq[-1]) > 1:
        from sympy import Poly, symbols
        p = Poly.from_list(g[::-1], gens=symbols('z')).sqf_part()
        seq = sturm([int(c) for c in reversed(p.all_coeffs())])
    return (len(seq[0])-1,
            variations([p[-1]*(-1)**(len(p)-1) for p in seq]),
            variations([p[0] for p in seq]))

def separators(lo, hi):
    d = len(lo)-1
    def value(g,t):
        return sum(c*t.numerator**i*t.denominator**(d-i) for i,c in enumerate(g))
    for scale in (1, 16, 128):
        points = sorted({-Fraction(m,scale)*Fraction(2)**e
                         for m in range(scale,2*scale) for e in range(-30,31)},
                        reverse=True)
        ans = []
        for t in points:
            sign = (-1)**(len(ans)+1)
            if sign*value(lo,t)>0 and sign*value(hi,t)>0:
                ans.append(t)
                if len(ans)==d-1: return [str(x) for x in ans]
    return None

for r in range(9,14):
    N = 2**(r-1)
    g0, delta = gamma_pair(r)
    def gk(k): return [a+k*b for a,b in zip(g0,delta)]
    for k in (0,1,N):
        assert kernel_H(r,k) == lift(gk(k),r-1), (r,k)
    hist = Counter()
    for k in range(N+1):
        g = gk(k)
        assert g[0]>0 and g[-1]>0
        data = sturm_data(g)
        hist[data] += 1
        sqdeg, vm, v0 = data
        if vm-v0 < sqdeg:
            H = kernel_H(r,k)
            assert H == lift(g,r-1)
            print("CANDIDATE r,k =",r,k,"G =",g,"H* =",H,
                  "(squarefree degree,V(-inf),V(0)) =",data, flush=True)
            break
    print("r =",r,"G0 ascending =",g0,"G1-G0 =",delta,
          "Sturm histogram =",dict(hist),
          "common negative separators, from 0 leftward =",separators(g0,gk(N)),
          flush=True)
```
