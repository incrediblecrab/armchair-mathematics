```python
from functools import cache
from math import comb
from fractions import Fraction

@cache
def gaussian(n, k, q):
    if k == 0 or k == n:
        return 1
    return gaussian(n-1, k-1, q) + q**k * gaussian(n-1, k, q)

def gamma(r, q, m):
    P = {}
    for s in reversed(range(r)):
        h = r-s
        for j in range(min(s, m)+1):
            i = s-j
            # The RHS (-x)^h minus the unique top-flat term.
            p = [(-1)**(h+1)] * h
            for (k, l), v in P.items():
                if k < i or l < j:
                    continue
                d = k+l-s
                w = (-1)**(d+1) * gaussian(r-i, k-i, q) * comb(m-j, l-j)
                for a, va in enumerate(v):
                    for b in range(a, a+d+1):
                        p[b] += w*va
            P[i,j] = p
    p = P[0,0][:]
    assert p == p[::-1]
    # Independent constant-term check: sum the proper-flat Mobius numbers.
    assert p[0] == (-1)**(r+1) * sum(
        (-1)**(i+j) * q**comb(i, 2) * gaussian(r,i,q) * comb(m,j)
        for j in range(min(m,r-1)+1) for i in range(r-j))
    g = []
    for a in range((r-1)//2+1):
        g.append(p[a])
        for b in range(r-2*a):
            p[a+b] -= g[-1]*comb(r-1-2*a,b)
    assert not any(p)
    return tuple(g)

def differences(values):
    v = list(values)
    out = []
    while v:
        out.append(v[0])
        v = [b-a for a,b in zip(v,v[1:])]
    return out

@cache
def gamma_basis(r,q):
    # Every proper flag uses at most r-1 distinct free points.
    return tuple(differences(col) for col in zip(*(gamma(r,q,m) for m in range(r))))

def evaluate(r,q,m):
    weights = [comb(m,k) for k in range(r)]
    return tuple(sum(a*b for a,b in zip(c,weights)) for c in gamma_basis(r,q))

def disc(g):
    if len(g) == 3:
        a,b,c = g
        return b*b-4*a*c
    a,b,c,d = g
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

def search(r):
    # In a proper flag a projective step i -> k has q-degree
    # (k-i)(r-k) <= sum_{h=i+1}^k (r-h). Thus deg_q(gamma) <= binom(r,2).
    e = 2 if r == 6 else 4
    Q, M = e*comb(r,2), e*(r-1)
    rows = []
    for q in range(2,Q+3):
        rows.append(differences(disc(evaluate(r,q,m)) for m in range(M+1)))
    C = [differences(col) for col in zip(*rows)]
    # D(q,m) = sum C[j][i] binom(q-2,i) binom(m,j).
    neg = [(j,i) for j,col in enumerate(C) for i,c in enumerate(col) if c < 0]
    pos = sum(c > 0 for col in C for c in col)
    print("rank",r,"discriminant Newton array (m,q) shape",(M+1,Q+1),
          "positive",pos,"negative",len(neg),"constant",C[0][0])
    for q,m in [(2,0),(2,8),(3,3**(r-2))]:
        g = gamma(r,q,m)
        assert g == evaluate(r,q,m)
        assert disc(g) == sum(comb(m,j)*comb(q-2,i)*c
                              for j,col in enumerate(C) for i,c in enumerate(col))
        print("example (r,q,m), gamma low-to-high, discriminant:",(r,q,m),g,disc(g))
    if not neg and C[0][0] > 0:
        print("Strictly positive discriminant for EVERY integer q>=2 and m>=0.")
        return
    print("first negative Newton indices (m,q):",neg[:20])
    print("fixed-q slices with a negative m-Newton coefficient:",
          [q for q,row in enumerate(rows,2) if min(row)<0])
    qs = [2,3,4,5,7,8,9,11,13,16,17,19,23,25,27,29,31,
          32,49,64,81,97,128,251,1024,65537,2**32,2**128]
    factors = [(1,100),(1,10),(1,4),(1,2),(3,4),(1,1),
               (4,3),(2,1),(4,1),(10,1),(100,1)]
    best = None
    tested = 0
    for q in qs:
        ms = set(range(16))
        for k in range(1,r):
            for a,b in factors:
                u = a*q**k//b
                ms.update([max(0,u-1),u,u+1])
        for m in sorted(ms):
            g = evaluate(r,q,m)
            assert min(g)>0
            D = disc(g)
            tested += 1
            if D < 0:
                assert gamma(r,q,m) == g
                print("COUNTEREXAMPLE (r,q,m), gamma, discriminant:",(r,q,m),g,D)
                return
            den = g[1]**2 if r==6 else (g[1]*g[2])**2
            score = Fraction(D,den)
            if best is None or score < best[0]:
                best = (score,q,m)
    print("targeted exact tests",tested,"minimum normalized discriminant at (q,m)",
          best[1:],"floor(10^9 * normalized discriminant)",(10**9*best[0])//1)

for r in (6,7):
    search(r)
```
