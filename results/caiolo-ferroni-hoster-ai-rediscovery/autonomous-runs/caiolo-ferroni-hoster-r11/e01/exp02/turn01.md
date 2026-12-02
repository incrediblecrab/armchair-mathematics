```python
from functools import cache
from math import comb
import sympy as sp
from sympy.polys.rings import ring

t, x = sp.symbols("t x")

def gamma(R, u, v, I, J):
    @cache
    def G(n, k, which):
        if k == 0 or k == n:
            return R.one
        w = (u, v)[which]
        return G(n-1, k-1, which) + w**k * G(n-1, k, which)

    F = {}
    for i in range(I+1):
        for j in range(J+1):
            h = [R.one] + [R.zero] * max(0, i+j-1)
            for a in range(i+1):
                for b in range(j+1):
                    d = i+j-a-b
                    if d < 2:
                        continue
                    w = G(i, a, 0) * G(j, b, 1)
                    for k, c in enumerate(F[a,b]):
                        wc = w*c
                        for l in range(1, d):
                            h[k+l] += wc
            assert h == h[::-1]
            F[i,j] = h
    h = F[I,J].copy()
    D = I+J-1
    g = []
    for k in range(D//2+1):
        c = h[k]
        g.append(c)
        for l in range(D-2*k+1):
            h[k+l] -= comb(D-2*k, l)*c
    assert not any(h) and g[0] == R.one
    return g

def discriminant(g):
    # The reciprocal gamma polynomial is monic, with the same discriminant.
    m = len(g)-1
    z = sp.symbols("z1:"+str(m+1))
    p = t**m + sum(c*t**(m-k) for k,c in enumerate(z,1))
    template = sp.Poly(sp.discriminant(p,t), *z)
    powers = [{e: c**e for e in range(template.degree(var)+1)}
              for c,var in zip(g[1:],z)]
    out = g[0].ring.zero
    for exps, coeff in template.terms():
        term = int(coeff)*g[0]
        for table,e in zip(powers,exps):
            if e:
                term *= table[e]
        out += term
    return out

def orthant_certificate(p):
    # Return coefficient signs of prod_i (2+y_i)^deg_i(p) p(1/(2+y_i)).
    # Nonnegative coefficients and positive constant certify positivity for
    # every field order, including 2, not just for the integer samples.
    if not p:
        return "identically zero"
    n = p.ring.ngens
    degrees = tuple(max(e[i] for e in p) for i in range(n))
    terms = {e:int(c) for e,c in p.items()}
    for i in range(n):
        new = {}
        for e,c in terms.items():
            power = degrees[i]-e[i]
            for k in range(power+1):
                key = e[:i]+(k,)+e[i+1:]
                new[key] = new.get(key,0) + c*comb(power,k)*2**(power-k)
        terms = {e:c for e,c in new.items() if c}
    neg = sum(c<0 for c in terms.values())
    pos = sum(c>0 for c in terms.values())
    return dict(degrees=degrees, positive=pos, negative=neg,
                constant_sign=int(sp.sign(terms.get((0,)*n,0))),
                raw_positive=sum(c>0 for c in map(int,p.values())),
                raw_negative=sum(c<0 for c in map(int,p.values())))

def specialize(g, orders):
    def ev(p):
        return sum(int(c)*sp.prod(sp.Rational(1,q)**e for q,e in zip(orders,exps))
                   for exps,c in p.items())
    return sp.Poly(sum(ev(c)*t**k for k,c in enumerate(g)), t, domain=sp.QQ)

def variations(signs):
    s = [a for a in signs if a]
    return sum(a!=b for a,b in zip(s,s[1:]))

def sturm_data(p):
    seq = p.sqf_part().sturm()
    left = [int(sp.sign(f.LC()))*(-1)**f.degree() for f in seq]
    right = [int(sp.sign(f.eval(0))) for f in seq]
    return left,right,variations(left)-variations(right)

def definition_check(I,J,Q,S):
    # Directly invert -bar(kappa) by convolution. For a dimension gap (i,j),
    # (chi^rev)^sgn is prod_h(Q^h*x-1) prod_h(S^h*x-1).
    @cache
    def ga(n,k,q):
        return 1 if k==0 or k==n else ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
    one = sp.Poly(1,x,domain=sp.ZZ)
    xm1 = sp.Poly(x-1,x,domain=sp.ZZ)
    @cache
    def reduced(i,j):
        k = one
        for n,q in ((i,Q),(j,S)):
            for h in range(n):
                k *= sp.Poly(q**h*x-1,x,domain=sp.ZZ)
        return k.exquo(xm1)
    H = {(0,0):one}
    for i in range(I+1):
        for j in range(J+1):
            if i+j:
                H[i,j] = sum((ga(i,a,Q)*ga(j,b,S)*H[a,b]*reduced(i-a,j-b)
                              for a in range(i+1) for b in range(j+1)
                              if (a,b)!=(i,j)), one.zero)
    return H[I,J]

for I,J in [(7,2),(9,2),(3,4)]:
    path = (J==2)
    if path:
        R,u = ring("u",sp.ZZ)
        v = u**2
    else:
        R,u,v = ring("u,v",sp.ZZ)
    print("\nvector dimensions", (I,J), flush=True)
    g = gamma(R,u,v,I,J)
    zeros = (0,)*R.ngens
    limit = [int(c.get(zeros,0)) for c in g]
    D = I+J-1
    print("limiting normalized H:", sp.factor(sum(
        c*x**k*(1+x)**(D-2*k) for k,c in enumerate(limit))), flush=True)
    orders = (2,) if path else (2,2)
    Q,S = (2,4) if path else orders
    p = specialize(g,orders)
    scale = Q**comb(I,2)*S**comb(J,2)
    h = sp.Poly(sum(scale*p.nth(k)*x**k*(1+x)**(D-2*k)
                    for k in range(p.degree()+1)),x)
    assert h == definition_check(I,J,Q,S)
    print("sample Q,S:", (Q,S), "unnormalized gamma ascending:",
          [int(scale*p.nth(k)) for k in range(p.degree()+1)],
          "Sturm signs (-infinity,0), count:", sturm_data(p), flush=True)
    delta = discriminant(g)
    print("gamma leading coefficient:", orthant_certificate(g[-1]), flush=True)
    print("gamma discriminant:", orthant_certificate(delta), flush=True)
    if delta:
        low = min(delta, key=lambda e:(sum(e),e))
        print("lowest total-degree discriminant term (exponents, coefficient):",
              low, delta[low], flush=True)
    if J==4:
        print("independent-order cubic coefficients ascending:",
              [str(c) for c in g], flush=True)
```
