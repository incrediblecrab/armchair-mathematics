```python
from functools import cache
from math import comb, gcd
from collections import Counter
import sympy as sp

x = sp.Symbol("x")

def mul(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, u in enumerate(p):
        for j, v in enumerate(q):
            r[i+j] += u*v
    return tuple(r)

@cache
def block(kind, s):
    # C[i,j] counts rank-j extensions of one fixed rank-i flat.
    if kind == "U":
        points, lines, through = s, comb(s, 2), s-1
    else:
        points = lines = s*s+s+1
        through = s+1
    C = [[1, points, lines, 1], [0, 1, through, 1],
         [0, 0, 1, 1], [0, 0, 0, 1]]
    A = sp.Matrix(4, 4, lambda i,j: C[i][j]*(-1)**(j-i) if i <= j else 0).inv()
    # Strictly upper entries of N = Z(-1)^(-1) Z(-x) - I.
    def N(i,j):
        return tuple((-1)**d * int(A[i,j-d]) * C[j-d][j]
                     for d in range(j-i+1))
    v = tuple(u+w for u,w in zip(mul(N(0,1),N(1,3)), mul(N(0,2),N(2,3))))
    return N(0,3), v, mul(mul(N(0,1),N(1,2)),N(2,3))

@cache
def tpower(kind, s, k, e):
    if e == 0:
        return (1,)
    if e == 1:
        return tuple(sum(comb(k,j)*v for j,v in enumerate(col,1))
                     for col in zip(*block(kind,s)))
    return mul(tpower(kind,s,k,e//2), tpower(kind,s,k,e-e//2))

def chow(a,b,n,q):
    R = 3*(a+b)
    h = [0]*R
    for k in range(1,R+1):
        p = mul(tpower("U",n,k,a), tpower("PG",q,k,b))
        for i in range(R-k+1):
            h[i+k-1] += p[i]
    h = [h[0]] + [h[i]-h[i-1] for i in range(1,R)]
    assert h == h[::-1] and h[0] == comb(n-1,2)**a * q**(3*b)
    return h

def gamma(h):
    d = len(h)-1
    g = []
    for i in range(d//2+1):
        g.append(h[i]-sum(v*comb(d-2*j,i-j) for j,v in enumerate(g)))
    return g

def primitive(p):
    while p and not p[-1]:
        p.pop()
    if p:
        c = gcd(*p)
        if c != 1:
            p = [v//c for v in p]
    return p

def variations(s):
    s = [v > 0 for v in s if v]
    return sum(u != v for u,v in zip(s,s[1:]))

def sturm(p):
    p = primitive(list(p))
    seq = [p]
    b = primitive([i*p[i] for i in range(1,len(p))])
    while b:
        seq.append(b)
        r = p[:]
        L = abs(b[-1])
        while len(r) >= len(b):
            shift = len(r)-len(b)
            c = r[-1] if b[-1] > 0 else -r[-1]
            r = [v*L for v in r]
            for i,v in enumerate(b):
                r[shift+i] -= c*v
            r = primitive(r)
        p,b = b,[-v for v in r]
    return (variations([s[-1]*(-1)**(len(s)-1) for s in seq]),
            variations([s[0] for s in seq]), len(seq[-1])-1)

def run():
    ns = (4,5,8,32,1024,10**6)
    qs = (2,3,4,16,256,2**20)
    totals, repeated = Counter(), Counter()
    for m in range(2,9):
        for a in sorted(range(1,m), key=lambda a: -abs(2*a-m)):
            b = m-a
            for n in ns:
                for q in qs:
                    h = chow(a,b,n,q)
                    g = primitive(gamma(h))
                    v,w,gcddeg = sturm(g)
                    sfdeg = len(g)-1-gcddeg
                    if v-w != sfdeg:
                        P = sp.Poly.from_list(h[::-1], gens=x)
                        S = P.sqf_part()
                        V,W,D = sturm([int(c) for c in S.clear_denoms(convert=True)[1].all_coeffs()[::-1]])
                        assert D == 0 and V-W < S.degree() and P.eval(0) != 0
                        print("COUNTEREXAMPLE (a,b,n,q):", (a,b,n,q))
                        print("H ascending:", h)
                        print("squarefree degree and Sturm variations at -infinity,0:", S.degree(),V,W)
                        return
                    totals[3*m] += 1
                    if gcddeg or len(h)-1-2*(len(g)-1) > 1:
                        repeated[3*m] += 1
                    if (a,b,n,q) == (1,2,4,2):
                        print("sample (1,2,4,2), H ascending:",h,
                              "primitive gamma:",g,"gamma Sturm:",(v,w,gcddeg), flush=True)
        print("rank",3*m,"certified",totals[3*m],"repeated-root cases",repeated[3*m], flush=True)
    print("ALL PASS:",sum(totals.values()),"parameter tuples; n =",ns,"q =",qs)

run()
```
