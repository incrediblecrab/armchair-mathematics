```python
from collections import defaultdict
from functools import cache
from math import comb
import sympy as sp

m, k, h = sp.symbols("m k h")
stable = [s for s in range(16) if not (s & (s << 1))]

@cache
def gaussian(q, n, j):
    if j == 0 or j == n:
        return 1
    return gaussian(q, n-1, j-1) + q**j * gaussian(q, n-1, j)

@cache
def profiles(q, mask):
    ranks = [0] + [i+1 for i in range(5) if mask >> i & 1]
    out = defaultdict(int)
    def visit(step, pg, free, line, seen, ways):
        if step == len(ranks):
            out[free, seen] += ways
            return
        gap = ranks[step] - ranks[step-1]
        for i in range(gap+1):
            # Delete only the singleton p, not larger subspaces through p.
            g = gaussian(q, 6-pg, i) - int(pg == 0 and i == 1)
            for z in range(min(gap-i, 3-line)+1):
                j = gap-i-z
                r = line+z
                bit = 1 if r == 1 else 2 if r == 2 else 0
                # Choose the terminal free subset later; count its internal flags now.
                visit(step+1, pg+i, free+j, r, seen | bit,
                      ways*g*comb(free+j, j))
    visit(1, 0, 0, 0, 0, 1)
    return dict(out)

def gamma_weights(q, M, weights):
    f = [sum(n*comb(M,j)*weights[v] for (j,v),n in profiles(q,R).items())
         for R in range(32)]
    for bit in (1,2,4,8,16):
        for R in range(32):
            if R & bit:
                f[R] -= f[R ^ bit]
    return tuple(sum(f[31 ^ S] for S in stable if S.bit_count() == d)
                 for d in range(3))

@cache
def gamma(q, M, K, H):
    return gamma_weights(q, M, (1, 3+K+H, 3+K+H+K*H, 6+3*(K+H)+2*K*H))

def interpolate(values):
    result = 0
    for j in range(len(values)):
        result += values[0]*sp.prod(m-i for i in range(j))/sp.factorial(j)
        values = [b-a for a,b in zip(values, values[1:])]
    return sp.Poly(result, m, domain=sp.QQ)

def disc(g):
    a,b,c = g
    return b*b-4*a*c

grid = list(range(65)) + [2**s for s in range(7,25)]
for q in (11,31,127):
    parts = []
    for d in range(3):
        A = interpolate([gamma(q,i,0,0)[d] for i in range(6)])
        B = interpolate([gamma(q,i,1,0)[d]-gamma(q,i,0,0)[d] for i in range(5)])
        J = interpolate([gamma(q,i,1,1)[d]-2*gamma(q,i,1,0)[d]+gamma(q,i,0,0)[d]
                         for i in range(4)])
        for i in (0,1,2,3,7):
            assert J.eval(i) == gamma_weights(q,i,(0,0,1,2))[d]
        parts.append((A,B,J))

    G = [sp.Poly(A.as_expr()+(k+h)*B.as_expr()+k*h*J.as_expr(),
                 m,k,h,domain=sp.QQ) for A,B,J in parts]
    for M,K,H in ((6,1,1),(9,3,7),(21,19,2)):
        assert tuple(P.eval({m:M,k:K,h:H}) for P in G) == gamma(q,M,K,H)
    D = disc(G)
    print("q =", q)
    print("gamma at (m,k,h)=(0,1,1):", gamma(q,0,1,1),
          "D:", disc(gamma(q,0,1,1)))
    print("J at m=0:", tuple(J.eval(0) for A,B,J in parts))
    print("minimum nonzero power coefficient of a,b,c:",
          tuple(min(P.coeffs()) for P in G))
    print("D: term count, constant, minimum nonzero coefficient:",
          len(D.terms()), D.coeff_monomial((0,0,0)), min(D.coeffs()))
    blocks = {}
    for u,v in ((0,0),(1,0),(2,0),(1,1),(2,1),(2,2)):
        C = sp.Poly(sum(co*m**e for (e,i,j),co in D.terms() if (i,j)==(u,v)),m)
        blocks[u,v] = (C.degree(), min(C.all_coeffs()))
    print("D block (k exponent,h exponent): (m degree, minimum coefficient):", blocks)

    best = None
    hit = None
    for M in grid:
        rows = [tuple(int(P.eval(M)) for P in row) for row in parts]
        for K in grid[1:]:
            g0 = [A+K*B for A,B,J in rows]
            g1 = [B+K*J for A,B,J in rows]
            al, de = disc(g1), disc(g0)
            be = disc([x+y for x,y in zip(g0,g1)])-al-de
            def value(H):
                return (al*H+be)*H+de
            if al < 0 or (al == 0 and be < 0):
                H = 1
                while value(H) >= 0:
                    H *= 2
                checks = [H]
            elif al > 0:
                lo = (-be)//(2*al)
                checks = {max(1,lo),max(1,lo+1)}
            else:
                checks = [1]
            for H in checks:
                result = (value(H),M,K,H)
                if best is None or result < best:
                    best = result
                if result[0] < 0 and hit is None:
                    hit = result
    print("grid with all integer h >= 1: best (D,m,k,h), first hit:", best, hit)
```
