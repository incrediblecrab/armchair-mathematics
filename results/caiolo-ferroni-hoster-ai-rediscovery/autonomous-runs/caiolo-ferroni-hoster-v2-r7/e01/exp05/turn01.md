```python
from itertools import product
from math import comb, prod
from functools import cache
import sympy as S

@cache
def pg(q, i, j):
    a = j-i
    return (prod(q**(4-i)-q**h for h in range(a)) //
            prod(q**a-q**h for h in range(a)))

def gamma(kind, q, v):
    r = 6 if kind == "PG+PG" else 7
    states = sorted((p for p in product(range(5), repeat=2) if sum(p)<r),
                    key=sum, reverse=True)
    H = {}
    # Z is the extension-count matrix, including one new top.
    # From the definitions H*=A^{-1}B, where A_ij=Z_ij*(-1)^e*[e+1]_x
    # and B_ij=Z_ij*(-x)^e, e=rank(j)-rank(i). Solve the top column.
    for i,j in states:
        d = r-i-j
        h = [(-1)**(d+1)]*d  # B_{p,top} - A_{p,top}
        for (k,l), hv in H.items():
            if k<i or l<j:
                continue
            e = k+l-i-j
            w = pg(q,i,k) * (pg(v,j,l) if kind=="PG+PG" else
                              (1 if l==4 else comb(v-j,l-j)))
            w *= (-1)**(e+1)
            for a,c in enumerate(hv):
                for b in range(e+1):
                    h[a+b] += w*c
        H[i,j] = h
    h = H[0,0].copy()
    g = []
    for a in range((r-1)//2+1):
        c = h[a]
        g.append(c)
        for b in range(r-2*a):
            h[a+b] -= c*comb(r-1-2*a,b)
    assert not any(h)
    return g

def disc(g):
    if len(g)==3:
        a,b,c = g
        return b*b-4*a*c
    d,c,b,a = g
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

X,Y = S.symbols("X Y")
one = S.Poly(1,X,Y,domain=S.QQ)
def basis(var,n):
    t = S.Poly(var,X,Y,domain=S.QQ)
    B = [one]
    for i in range(n):
        B.append((B[-1]*(t-i)).mul_ground(S.Rational(1,i+1)))
    return B

def interp(values,B):
    p = one*0
    for b in B:
        p += b*values[0]
        values = [v-u for u,v in zip(values,values[1:])]
    return p

def stats(p):
    cs = list(p.coeffs())
    return (p.degree_list(),len(cs),sum(c<0 for c in cs),min(cs))

for kind,start,dy in [("PG+PG",2,6),("PG+U",4,3)]:
    # Each PG(3,q) chain weight has q-degree <= binom(4,2)=6.
    # A uniform chain can use at most three powers of n before its top.
    grid = [[gamma(kind,2+i,start+j) for j in range(dy+1)] for i in range(7)]
    bx,by = basis(X,6),basis(Y,dy)
    G = [interp([interp([g[k] for g in row],by) for row in grid],bx)
         for k in range(len(grid[0][0]))]
    D = disc(G)
    for q,v in [(11,17),(31,64)]:
        assert [p.eval({X:q-2,Y:v-start}) for p in G] == gamma(kind,q,v)
    print(kind,"X=q-2, Y=second parameter minus",start,flush=True)
    print("base gamma and discriminant:",grid[0][0],disc(grid[0][0]))
    print("D: (bidegree, nonzero terms, negative terms, min coefficient)",stats(D))
    if any(c<0 for c in D.coeffs()):
        if kind=="PG+PG":
            wedge = S.Poly(D.as_expr().subs(Y,X+Y),X,Y)
            print("ordered wedge Y=(q-2)+(s-q):",stats(wedge))
        for q in (2,3,4,5,7,8,9,16,31,64,256,1024,65536):
            p = D.eval(X,q-2)
            roots = [] if min(p.coeffs())>0 and p.eval(0)>0 else p.intervals(
                eps=S.Rational(1,16),inf=0)
            print("q, sign at Y=0, nonnegative Y root intervals:",q,S.sign(p.eval(0)),roots)
    print(flush=True)
```
