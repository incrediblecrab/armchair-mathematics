```python
from math import comb, factorial, gcd
from fractions import Fraction
from functools import reduce
from itertools import product
import sympy as sp

def solve(tip, n, m):
    # Rank-7 truncation; class 1 has size-m legs, class 2 has size-two legs.
    N, S = (n, 0) if tip else (3, n)
    states = sorted((a+b+k, k, a, b)
                    for k in (0, 1)
                    for a in range(min(6, N)+1)
                    for b in range(min(6-a, S)+1)
                    if a+b+k <= 6 and (not k or a+b or tip))
    states.append((7, 2, 0, 0))
    h = [None]*len(states)
    h[-1] = [1]
    # V_st=(-x)^d, K=(chi^rev)^sgn. Then V*K=zeta^sgn, and
    # V*(H*)^{-1}=(x*V-zeta^sgn)/(x-1)=D. Solve D*H*=V.
    for i in reversed(range(len(states)-1)):
        r, k, a, b = states[i]
        p = [0]*(8-r)
        p[-1] = (-1)**(7-r)
        for j in range(i+1, len(states)):
            t, l, c, e = states[j]
            if l == 2:
                w = 1
            elif t <= r or k > l or c < a or e < b:
                continue
            else:
                w = comb(N-a, c-a)*comb(S-b, e-b)
                if l == 0:
                    w *= m**(c-a)*2**(e-b)
            d = t-r
            w *= (-1)**d
            for u, v in enumerate(h[j]):
                for s in range(d+1):
                    p[u+s] -= w*v
        assert p[-1] == 0
        h[i] = p[:-1]
    p = h[0]
    g = []
    for i in range(4):
        g.append(p[i]-sum(g[j]*comb(6-2*j, i-j) for j in range(i)))
    assert p == [sum(g[j]*comb(6-2*j, i-j) for j in range(4)
                     if 0 <= i-j <= 6-2*j) for i in range(7)]
    return tuple(g), tuple(p)

def differences(v):
    out = []
    while v:
        out.append(v[0])
        v = [b-a for a,b in zip(v,v[1:])]
    return out

def basis(d):
    # Coefficients of d! * binomial(u,i) for i=0,...,d.
    out, p = [], [1]
    for i in range(d+1):
        out.append([c*(factorial(d)//factorial(i)) for c in p])
        p = [a-i*b for a,b in zip([0]+p, p+[0])]
    return out

U,W = sp.symbols("U W")
def certificate(tip):
    n0,m0,q = (7,2,6) if tip else (3,3,3)
    name = "retained" if tip else "deleted"
    samples = [[solve(tip,n0+i,m0+j)[0] for j in range(q+1)] for i in range(7)]
    print(name, "base (n,m), gamma ascending, H ascending:",
          (n0,m0), *solve(tip,n0,m0), flush=True)
    bu,bw = basis(6),basis(q)
    cs = []
    for k in range(4):
        diffw = [differences([g[k] for g in row]) for row in samples]
        co = {}
        for j in range(q+1):
            for i,v in enumerate(differences([row[j] for row in diffw])):
                for a,A in enumerate(bu[i]):
                    for b,B in enumerate(bw[j]):
                        co[a,b] = co.get((a,b),0) + v*A*B
        cs.append(co)
    div = reduce(gcd, (v for co in cs for v in co.values()), 0)
    G = [sp.Poly.from_dict({ij:v//div for ij,v in co.items() if v},
                          (U,W), domain=sp.ZZ) for co in cs]
    scale = Fraction(factorial(6)*factorial(q), div)
    for u,w in [(0,0),(7,q+1),(16,19),(53,103)]:
        exact = solve(tip,n0+u,m0+w)[0]
        assert all(g.eval({U:u,W:w}) == scale*z for g,z in zip(G,exact))
    a,b,c,d = G  # constant through cubic coefficient
    disc = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d
    def stats(p):
        cs = p.coeffs()
        return (p.degree(U),p.degree(W),len(cs),sum(v<0 for v in cs),
                min(cs),p.nth(0,0))
    print("scale multiplying gamma =",scale,
          "; statistics = (U-degree,W-degree,nonzero,negative,min nonzero,constant)")
    print("gamma coefficient stats", [stats(p) for p in G])
    print("discriminant stats",stats(disc), flush=True)

    # Seek two low-denominator common separators, also certified coefficientwise.
    dic = [g.as_dict() for g in G]
    rows = [tuple(int(h.get(ij,0)) for h in dic)
            for ij in sorted(set().union(*(h.keys() for h in dic)))]
    rats = sorted({Fraction(i,j) for i in range(1,21) for j in range(1,81)},
                  key=lambda z:(z.numerator+z.denominator,z.denominator))
    neg, pos = [], []
    for t in rats:
        i,j = t.numerator,t.denominator
        vals = [A*j**3-B*i*j*j+C*i*i*j-D*i**3 for A,B,C,D in rows]
        const = sum(int(G[k].nth(0,0))*(-i)**k*j**(3-k) for k in range(4))
        if max(vals)<=0 and const<0:
            neg.append((t,min(-v for v in vals if v),-const))
        if min(vals)>=0 and const>0:
            pos.append((t,min(v for v in vals if v),const))
    pair = next(((f,s) for f in neg for s in pos if f[0]<s[0]),None)
    print("common separators (absolute argument,min nonzero signed coeff,signed constant):",pair)
    if stats(disc)[3] and pair is None:
        for u,w in product(list(range(21))+[40,100,1000],repeat=2):
            D = disc.eval({U:u,W:w})
            if D < 0:
                print("COUNTEREXAMPLE",name,n0+u,m0+w,solve(tip,n0+u,m0+w),
                      "scaled discriminant",D)
                break
        else:
            print("No negative discriminant on fallback grid")
    print(flush=True)

for tip in (True,False):
    certificate(tip)
```
