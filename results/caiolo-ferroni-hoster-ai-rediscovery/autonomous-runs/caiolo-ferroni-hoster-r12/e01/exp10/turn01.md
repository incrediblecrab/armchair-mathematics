```python
from functools import cache
from itertools import combinations
from math import prod
from fractions import Fraction
import sympy as sp

@cache
def partial_partitions(r):
    # Omitted vertices form the saturated set Z.
    if r == 0:
        return ((),)
    v = r - 1
    out = []
    for p in partial_partitions(v):
        out.extend((p, p + ((v,),)))
        for i, B in enumerate(p):
            out.append(p[:i] + (B + (v,),) + p[i+1:])
    return tuple(out)

@cache
def chow(W):
    r = len(W)
    if not r:
        return (1,)

    @cache
    def trees(B):
        if len(B) == 1:
            return 1
        a, b = B[:2]
        total = 0
        # Cut the first edge on the unique tree path from a to b.
        for j in range(len(B)-1):
            for extra in combinations(B[2:], j):
                S = (b,) + extra
                link = sum(W[a][v] for v in S)
                if link:
                    R = tuple(v for v in B if v not in S)
                    total += link * trees(S) * trees(R)
        return total

    @cache
    def cross(B, C):
        return sum(W[i][j] for i in B for j in C)

    # Z_{st}=(-x)^d and K=(chi^rev)^sgn. From the definitions,
    # (Z H^{-1})_{st}=((x Z - Z K)/(x-1))_{st}=(-1)^d(1+...+x^d).
    h = [0]*r + [(-1)**r]
    for p in partial_partitions(r):
        d = r - len(p)
        if not d:
            continue
        mult = prod(trees(B) for B in p)
        if not mult:
            continue
        Q = tuple(tuple(0 if B == C else cross(B,C) for C in p) for B in p)
        scale = -((-1)**d)*mult
        for j, c in enumerate(chow(Q)):
            for k in range(d+1):
                h[j+k] += scale*c
    assert h.pop() == 0 and h == h[::-1]
    return tuple(h)

def graph(which, m, n):
    W = [[0]*6 for _ in range(6)]
    if which == "K24":
        edges = [(i,j,(m,n)[i]) for i in range(2) for j in range(2,6)]
    else:
        edges = [(i,(i+1)%6,m) for i in range(6)] + [(i,i+3,n) for i in range(3)]
    for i,j,w in edges:
        W[i][j] = W[j][i] = w
    # One graph loop is implicit on every vertex, including after contraction.
    return tuple(map(tuple,W))

def gamma(which,m,n):
    h = chow(graph(which,m,n))
    a = h[0]
    b = h[1]-5*a
    return (a,b,h[2]-10*a-3*b)

u,v = sp.symbols("u v")
ij = [(i,d-i) for d in range(6) for i in range(d+1)]
Vinv = sp.Matrix([[U**i * V**j for i,j in ij] for U,V in ij]).inv()
nodes = list(range(1,65)) + [100,1000,10**5,10**8]

for which in ("K24", "cycle_matching"):
    values = sp.Matrix([gamma(which,U+1,V+1) for U,V in ij])
    C = Vinv*values
    assert all(c.is_Integer for c in C)
    g = [sp.Poly(sum(C[k,j]*u**i*v**l for k,(i,l) in enumerate(ij)),u,v)
         for j in range(3)]
    f = sp.lambdify((u,v),[p.as_expr() for p in g],modules="math")
    for m,n in [(7,1),(3,8),(8,13)]:
        assert tuple(f(m-1,n-1)) == gamma(which,m,n)

    D = g[1]**2 - 4*g[0]*g[2]
    print("\nTEMPLATE",which,"variables u=m-1, v=n-1")
    print("gamma coefficient columns, order (i,d-i) for d=0..5, i=0..d:")
    for j in range(3):
        print(list(C[:,j]))
    print("H(1,1) ascending coefficients:",chow(graph(which,1,1)))
    print("D(1,1) in original parameters:",D.coeff_monomial((0,0)))
    def stats(p):
        cs = p.coeffs()
        return (p.total_degree(),len(cs),sum(c<0 for c in map(int,cs)),min(cs),max(cs))
    print("shifted D (degree, nonzero count, negative count, min, max):",stats(D))
    if min(D.coeffs()) < 0:
        for name,sub in [("m>=n",{u:u+v}),("n>=m",{v:u+v})]:
            q = sp.Poly(D.as_expr().subs(sub),u,v)
            print("cone",name,stats(q))

    least_d = least_rel = None
    for m in nodes:
        for n in nodes:
            a,b,c = f(m-1,n-1)
            disc = b*b-4*a*c
            key = (disc,m,n)
            if least_d is None or key < least_d:
                least_d = key
            key = (Fraction(disc,b*b),m,n)
            if least_rel is None or key < least_rel:
                least_rel = key
    print("grid size",len(nodes)**2,"min (D,m,n)",least_d,
          "min (D/gamma1^2,m,n)",least_rel)
    if least_d[0] < 0:
        disc,m,n = least_d
        a,b,c = gamma(which,m,n)
        assert disc == b*b-4*a*c
        print("COUNTEREXAMPLE",which,m,n,"H",chow(graph(which,m,n)),
              "gamma",(a,b,c),"D",disc)
```
