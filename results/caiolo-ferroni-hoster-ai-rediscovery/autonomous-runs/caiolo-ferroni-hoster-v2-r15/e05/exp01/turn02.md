```python
from math import comb
from fractions import Fraction
from functools import cache
import sympy as sp

def gamma(p):
    D = len(p) - 1
    g = []
    for i in range(D//2 + 1):
        g.append(p[i] - sum(v*comb(D-2*j, i-j) for j,v in enumerate(g)))
    assert all(p[i] == sum(v*comb(D-2*j, i-j) for j,v in enumerate(g)
                           if 0 <= i-j <= D-2*j) for i in range(D+1))
    return tuple(g)

def direct_mixed():
    n = 12
    E = (1 << n) - 1
    blocks = [range(7), (0,7,8,9), (1,9,10,11), (2,7,10), (3,8,11)]
    lines = [sum(1 << i for i in B) for B in blocks]
    assert all((L & K).bit_count() <= 1 for i,L in enumerate(lines) for K in lines[:i])

    def nr(C):
        if C.bit_count() < 3:
            return C.bit_count()
        return 2 if any(C & ~L == 0 for L in lines) else 3

    r = [F.bit_count() + nr(E ^ F) - 3 for F in range(E+1)]
    flats = [F for F in range(E+1)
             if all(r[F | (1 << j)] > r[F] for j in range(n) if not F >> j & 1)]
    fs = set(flats)
    up = {}
    for F in flats:
        W = E ^ F
        out = []
        while True:
            if F | W in fs:
                out.append(F | W)
            if W == 0:
                break
            W = (W-1) & (E ^ F)
        up[F] = out[::-1]

    H = {E:(1,)}
    for F in reversed(flats[:-1]):
        # a[T][j] = sum_{F<=W<=T, rank(W)-rank(F)=j} mu(F,W).
        a = {T:[0]*(r[T]-r[F]+1) for T in up[F]}
        for W in up[F]:
            j = r[W]-r[F]
            mu = 1 if W == F else -sum(a[W])
            for T in up[W]:
                a[T][j] += mu
        p = [0]*(r[E]-r[F])
        for T in up[F][1:]:
            d = r[T]-r[F]
            assert sum(a[T]) == 0
            prefix = 0
            for j in range(d):
                prefix += a[T][j]
                reduced = -((-1)**d)*prefix
                for k,v in enumerate(H[T]):
                    p[k+j] += reduced*v
        assert p == p[::-1]
        H[F] = tuple(p)

    g = gamma(H[0])
    x = sp.symbols("x")
    poly = sp.Poly.from_list(g[::-1], gens=x)
    sq = poly.sqf_part()
    seq = sq.sturm()
    def variations(vals):
        signs = [sp.sign(v) for v in vals if v != 0]
        return sum(a != b for a,b in zip(signs, signs[1:]))
    sturm = tuple(variations(vals) for vals in (
        [p.LC()*(-1)**p.degree() for p in seq],
        [p.eval(0) for p in seq], [p.LC() for p in seq]))
    print("explicit blocks:", [list(B) for B in blocks], "dual flats:", len(flats),
          "direct H:", H[0], "gamma:", g, "squarefree degree:", sq.degree(),
          "Sturm (-inf,0,+inf):", sturm, flush=True)
    return H[0]

mixed = direct_mixed()

def rk(a,b):
    return min(3, min(a,2)+b)

@cache
def cyc(a,b):
    return (not a or rk(a-1,b) == rk(a,b)) and (not b or rk(a,b-1) == rk(a,b))

@cache
def basis(a,b):
    if not cyc(a,b):
        if a and rk(a-1,b) < rk(a,b):
            return basis(a-1,b)
        return basis(a,b-1)
    if a+b == 0:
        return (1,)
    k = a+b-rk(a,b)
    diff = [0]*(k+2)
    for i in range(a+1):
        for j in range(b+1):
            if (i,j) == (a,b) or not cyc(i,j):
                continue
            d = k-i-j+rk(i,j)
            m = (-1)**(d+1)*comb(a,i)*comb(b,j)
            for e,v in enumerate(basis(i,j)):
                z = m*v
                diff[e] += z
                diff[e+d+1] -= z
    p = []
    v = 0
    for z in diff[:k+1]:
        v += z
        p.append(v)
    assert p.pop() == -((-1)**k) and p == p[::-1]
    return tuple(p)

def ev(g,c):
    if c is None:
        return (-1)**(len(g)-1)*g[-1]
    p,q = c.numerator,c.denominator
    h, power = g[-1], 1
    for a in g[-2::-1]:
        power *= q
        h = p*h + power*a
    return h

zero = Fraction(0)
grid = [-Fraction(m,16)*Fraction(2)**e for e in range(-80,13) for m in range(16,32)]
rows, basis_count, total_cuts, checks = [], 0, 0, 0
for n in range(12,51):
    P = {0:basis(0,n), **{s:basis(s,n-s) for s in range(3,n)}}
    if n == 12:
        pred = tuple(P[7][j] + 2*(P[4][j]-P[0][j]) + 2*(P[3][j]-P[0][j])
                     for j in range(n-3))
        assert mixed == pred
    G = {s:gamma(p) for s,p in P.items()}
    d = len(G[0])-1
    costs = {s:comb(s,2) for s in range(3,n)}
    def check(c,i,use_outside):
        sign = (-1)**i
        if sign*ev(G[0],c) <= 0:
            return False
        V = {s:sign*ev(g,c) for s,g in G.items()}
        if min(V.values()) <= 0:
            return False
        for L in range(3,n-1):
            S = range(3,min(L,n-L+1)+1)
            B = comb(n,2)-costs[L]
            if all(costs[s]*V[L] + B*(V[s]-V[0]) > 0 for s in S):
                continue
            if not use_outside:
                return False
            Q = comb(n-L,2)
            if not all(comb(s-1,2)*V[L] + Q*(V[s]-V[0]) > 0 for s in S):
                return False
        return True

    for use_outside in (False,True):
        if not check(zero,0,use_outside) or not check(None,d,use_outside):
            continue
        cuts = [zero]
        for c in grid:
            if check(c,len(cuts),use_outside):
                cuts.append(c)
                if len(cuts) == d:
                    break
        if len(cuts) == d:
            break
    else:
        raise ArithmeticError(("no dyadic certificate",n))
    cuts.append(None)
    rows.append((n,d,use_outside))
    basis_count += len(P)
    total_cuts += len(cuts)
    checks += len(cuts)*sum(min(L,n-L+1)-2 for L in range(3,n-1))
    if n in (12,30,50):
        print("n:",n,"exact dyadic separators (0 towards -inf):",list(map(str,cuts)),
              "outside-pair bound used:",use_outside,flush=True)
    if n == 12:
        simple = [zero,Fraction(-1,64),Fraction(-1,8),Fraction(-1),None]
        print("n=12 simple cuts pass for entire family with pair bound alone:",
              all(check(c,i,False) for i,c in enumerate(simple)),flush=True)

print("certified n:",[n for n,_,_ in rows],
      "needed outside-pair fallback:",[n for n,_,b in rows if b],
      "basis polynomials:",basis_count,"certifying cuts including endpoints:",total_cuts,
      "(cut,L,s) tests in final certificates:",checks,flush=True)
```
