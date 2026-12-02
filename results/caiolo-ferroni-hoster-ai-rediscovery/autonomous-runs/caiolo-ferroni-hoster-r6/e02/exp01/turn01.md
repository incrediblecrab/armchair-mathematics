```python
from functools import cache
from math import comb, gcd
from collections import Counter
import sympy as sp

t = sp.symbols("t")

def flag_gamma(r, m):
    B = 2**(r-1)

    @cache
    def flags(kind, n, mask):
        if not mask:
            return 1
        s = mask.bit_length()
        rest = mask ^ (1 << (s-1))
        if kind == "single":  # fixed transversal or partial transversal
            return comb(n, s) * flags("single", s, rest)
        ans = 0
        if s <= (r-2 if kind == "top" else n):
            ans += comb(n, s) * 2**s * flags("single", s, rest)
        if s >= 2:
            ans += comb(n, s-1) * flags("legs", s-1, rest)
        if kind == "top" and s == r-1:
            ans += (B-m)*flags("single", r, rest)
            ans += r*m*flags("single", r-1, rest)
        return ans

    full = B-1
    beta = [flags("top", r, a) for a in range(B)]
    for i in range(r-1):
        bit = 1 << i
        for a in range(B):
            if a & bit:
                beta[a] -= beta[a ^ bit]
    G = [0]*((r-1)//2+1)
    for s in range(B//2):
        if not (s & (s << 1)):
            G[s.bit_count()] += beta[full ^ s]
    return G

def kernel_value(r, m, x):
    # F=K^{-1}: compute its bottom row on flat types using FK=I.
    # H*(bottom,top)=(FV)(bottom,top).
    K = [(-1)**j*sum(x**i for i in range(j+1)) for j in range(r+1)]
    V = [(-x)**j for j in range(r+1)]
    P = [1]
    for k in range(1, r):
        P.append(-sum(comb(k,s)*P[s]*K[k-s] for s in range(k)))
    L = {}
    for k in range(1, r-1):
        L[k] = -sum(comb(k,s)*2**s*P[s]*K[k+1-s] for s in range(k+1))
        L[k] -= sum(comb(k,j)*L[j]*K[k-j] for j in range(1,k))
    old = -sum(comb(r,s)*P[s]*K[r-1-s] for s in range(r-1))
    by_rank = [0]*r
    for s in range(r-1):
        by_rank[s] += comb(r,s)*2**s*P[s]
    for k, f in L.items():
        by_rank[k+1] += comb(r,k)*f
    by_rank[r-1] += (2**(r-1)-m)*old + r*m*P[r-1]
    return sum(a*(V[r-s]-K[r-s]) for s,a in enumerate(by_rank))

def expand_H(r, G):
    h = [0]*r
    for i,a in enumerate(G):
        for j in range(r-2*i):
            h[i+j] += a*comb(r-1-2*i,j)
    return h

def eval_poly(p, x):
    y = 0
    for a in reversed(p):
        y = y*x+a
    return y

def primitive(p):
    while p and not p[-1]:
        p.pop()
    d = gcd(*p)
    return [v//d for v in p] if p else []

def variations(signs):
    s = [a > 0 for a in signs if a]
    return sum(i != j for i,j in zip(s,s[1:]))

def sturm(p):
    # Each pseudo-division step rescales the dividend by a POSITIVE number.
    a = primitive(list(p))
    b = primitive([i*a[i] for i in range(1,len(a))])
    seq = [a]
    while b:
        seq.append(b)
        while len(a) >= len(b):
            shift = len(a)-len(b)
            u, v = abs(b[-1]), a[-1]*(1 if b[-1]>0 else -1)
            a = primitive([u*c-(v*b[i-shift] if i>=shift else 0)
                           for i,c in enumerate(a)])
        a,b = b,[-c for c in a]
    if len(seq[-1]) != 1:
        sq = sp.Poly.from_list(p[::-1],t).sqf_part()
        return sturm(list(map(int,sq.all_coeffs()[::-1])))
    return (len(seq[0])-1,
            variations([q[-1]*(-1)**(len(q)-1) for q in seq]),
            variations([q[0] for q in seq]),
            variations([q[-1] for q in seq]))

def separators(p, q):
    intervals = []
    for a in (p,q):
        I = sp.Poly.from_list(a[::-1],t).intervals(eps=sp.Rational(1,10**7))
        if len(I) != len(a)-1 or any(mult != 1 for _,mult in I):
            return None
        intervals.append([ab for ab,_ in I])
    nodes = []
    for i in range(len(p)-2):
        lo = max(I[i][1] for I in intervals)
        hi = min(I[i+1][0] for I in intervals)
        if lo >= hi:
            return None
        for d in range(1,10001):
            v = sp.Rational(sp.floor(lo*d)+1,d)
            if v < hi:
                break
        else:
            v = (lo+hi)/2
        nodes.append(v)
    for a in (p,q):
        signs = [(-1)**(len(a)-1)*a[-1]] + [eval_poly(a,v) for v in nodes+[0]]
        assert all(u*v < 0 for u,v in zip(signs,signs[1:]))
    return nodes

for r in range(9,14):
    B = 2**(r-1)
    p = flag_gamma(r,0)
    delta = [v-u for u,v in zip(p,flag_gamma(r,1))]
    gamma = lambda m: [a+m*b for a,b in zip(p,delta)]
    assert flag_gamma(r,B) == gamma(B)
    for m in (0,1,B//2,B):
        h = expand_H(r,gamma(m))
        assert all(kernel_value(r,m,x) == eval_poly(h,x) for x in range(r+1))
    hist = Counter()
    failures = 0
    for m in range(B+1):
        g = gamma(m)
        d, vm, vz, vp = sturm(g)
        hist[d,vm,vz,vp] += 1
        if vm-vz != d or g[0] == 0:
            failures += 1
            if failures == 1:
                h = expand_H(r,g)
                assert all(kernel_value(r,m,x) == eval_poly(h,x) for x in range(r+1))
                print("FIRST EXCEPTION:",r,m,"Gamma",g,"H*",h,
                      "square-free Sturm (degree,V(-inf),V(0),V(+inf)):",
                      sturm(g),sturm(h),flush=True)
    print("r =",r,"Gamma0 =",p,"delta =",delta,
          "\nSturm (degree,V(-inf),V(0),V(+inf)) frequencies =",dict(hist),
          "\ncommon rational separators =",separators(p,gamma(B)),
          "failures =",failures,flush=True)
```
