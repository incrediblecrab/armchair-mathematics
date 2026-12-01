```python
from math import comb
from fractions import Fraction
from collections import Counter
import sympy as sp

K = 12
t = sp.Symbol("t")
rank = {1:1, 2:2, 3:2, 5:2, 8:3}
sub = {1:{1:1}, **{s:{1:s,s:1} for s in (2,3,5)},
       8:{1:8,2:12,3:2,5:1,8:1}}

# Gamma polynomial of 1+x+...+x^j in symmetric degree j.
U = [[(-1)**a*comb(j-a,a) for a in range(j//2+1)] for j in range(K+4)]

def addprod(dst, f, g, m):
    for i,a in enumerate(f):
        for j,b in enumerate(g):
            dst[i+j] += m*a*b

def pol(g):
    return sp.Poly.from_list(g[::-1],t,domain=sp.ZZ).primitive()[1]

def compute(q):
    B = [[0]*(K+1) for _ in range(K+1)]
    B[0][0] = 1
    for i in range(1,K+1):
        for j in range(i+1):
            B[i][j] = (B[i-1][j-1] if j else 0) + q**j*B[i-1][j]

    pure = [[1]]
    for n in range(1,K+1):
        f = [0]*(1+n//2)
        for j in range(n):
            gap = n-j
            addprod(f,pure[j],U[gap],(-1)**(gap+1)*B[n][j])
        pure.append(f)

    # Compute only h=0 by mixed types, directly in the gamma basis.
    mixed, empty_kernel_points = {}, {}
    for d in range(K+1):
        for T in (1,2,3,5,8):
            n = d+rank[T]
            f = [(-1)**(n+1)*a for a in U[n]]
            p = [(-1)**(n+1)*a for a in U[n-1]]
            for S,m in sub[T].items():
                for c in range(d+1):
                    gap = n-c-rank[S]
                    if not gap:
                        continue
                    w = (-1)**(gap+1)*m*B[d][c]*q**((d-c)*rank[S])
                    addprod(f,mixed[S,c],U[gap],w)
                    addprod(p,mixed[S,c],U[gap-1],w)
            mixed[T,d] = f
            if T == 8:
                empty_kernel_points[d] = p

    # Split each chain at its largest pure subspace C. Above C the mixed
    # suffix is the h=0 problem in kernel dimension k-dim(C).
    G = {}
    for k in range(2,K+1):
        for h in range(k+1):
            g = [0]*(1+(k+2)//2)
            for c in range(h+1):
                addprod(g,pure[c],empty_kernel_points[k-c],B[h][c])
            assert min(g)>0
            G[k,h] = g
    return G

def variations(s):
    return sum(a!=b for a,b in zip(s,s[1:]))

def cauchy_index(p,b):
    # For p simple and real-rooted this is sum sign(b(alpha)/p'(alpha)).
    r = b.prem(p)
    seq = [p]
    while not r.is_zero:
        seq.append(r.primitive()[1])
        a,b = seq[-2:]
        r = -a.prem(b if b.LC()>0 else -b)
    signs = [1 if a.LC()>0 else -1 for a in seq]
    return (variations([s*(-1)**a.degree() for a,s in zip(seq,signs)])
            - variations(signs))

def rat(x):
    return Fraction(int(x.p),int(x.q))

def scaled_intervals(g,q):
    intervals = pol(g).intervals(eps=sp.Rational(1,10**18))
    assert len(intervals) == len(g)-1 and all(m==1 for ab,m in intervals)
    return [(rat(a)/q,rat(b)/q) for (a,b),m in intervals]

def choose_cuts(rows):
    out = []
    for j in range(len(rows[0])-1):
        a,b = max(r[j][1] for r in rows),min(r[j+1][0] for r in rows)
        if a>=b:
            return None
        for d in range(1,1001):
            n = -((-b.numerator*d)//b.denominator)-1
            if Fraction(n,d)>a:
                out.append(Fraction(n,d))
                break
        else:
            out.append((a+b)/2)
    return out

def verify(q,g,cuts):
    degree = len(g)-1
    for j,cut in enumerate(cuts):
        a,b = (q*cut).as_integer_ratio()
        v = sum(x*a**i*b**(degree-i) for i,x in enumerate(g))
        assert (-1)**(degree-j-1)*v > 0

allG, extremes = {}, {}
for q in (5,7,11):
    G = compute(q)
    if q==5:
        assert G[2,0]==[1005888,2113428,287296]
        assert G[2,2]==[1015625,2130065,287310]
    stats = Counter()
    for k in range(2,K+1):
        deg = (k+2)//2
        for h in range(k):
            idx = cauchy_index(pol(G[k,h]),pol(G[k,h+1]))
            stats[deg,idx] += 1
            if idx!=deg:
                print("ordering exception",q,k,h,idx,flush=True)
        extremes[q,k] = [scaled_intervals(G[k,h],q) for h in (0,k)]
    print("q, (degree,index):adjacent pairs",q,sorted(stats.items()),flush=True)
    allG[q] = G

# Try to share a single cut table even across both k's of each equal degree.
for deg in range(2,8):
    ks = [k for k in range(2,K+1) if (k+2)//2==deg]
    groups = [ks]
    if choose_cuts([r for q in allG for k in ks for r in extremes[q,k]]) is None:
        groups = [[k] for k in ks]
    for group in groups:
        cuts = choose_cuts([r for q in allG for k in group for r in extremes[q,k]])
        if cuts is None:
            print("no pooled t/q cuts found for k",group)
            continue
        for q,G in allG.items():
            for k in group:
                for h in range(k+1):
                    verify(q,G[k,h],cuts)
        print("k",group,"verified t/q cuts",[str(c) for c in cuts])
```
