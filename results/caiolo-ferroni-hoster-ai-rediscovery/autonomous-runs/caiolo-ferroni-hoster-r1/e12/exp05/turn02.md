```python
from functools import cache
from itertools import product
from math import comb, factorial
import sympy as sp

# A closed trace pair is determined by the sum W of the two K-traces.
# W is zero, a left-only/right-only/shared line, or the whole plane.
# Distinct lines cannot be nested, even if they have the same type.
dims = {"0": (0,0,0), "L": (1,0,1), "R": (0,1,1),
        "B": (1,1,1), "P": (2,2,2)}

@cache
def gb(q,n,k):
    if not 0 <= k <= n:
        return 0
    if k == 0 or k == n:
        return 1
    return gb(q,n-1,k-1) + q**k*gb(q,n-1,k)

@cache
def side(q,m,p,u,trace):
    return q**((2-trace)*(u-p))*gb(q,m-p,u-p)

def gamma(q,twist):
    shared = {"identity": q+1, "translation": 1, "scaling": 2}[twist]
    mult = {"0": 1, "L": q+1-shared, "R": q+1-shared, "B": shared, "P": 1}
    states = sorted(((p+t+dims[w][2],p,t,w)
                     for p,t,w in product(range(4),range(5),dims) if mult[w]),
                    reverse=True)
    done = []
    for r,p,t,w in states:
        d = 9-r
        v = [0]*d + [(-1)**d]
        for s,u,j,y,f in done:
            if u<p or j<t or not (w=="0" or y=="P" or w==y):
                continue
            h = s-r
            assert h>0
            dl,dr,_ = dims[y]
            n = side(q,3,p,u,dl)*side(q,4,t,j,dr)
            if w=="0":
                n *= mult[y]
            coeff = -((-1)**h)*n
            for i,a in enumerate(f):
                for k in range(i,i+h+1):
                    v[k] += coeff*a
        if d:
            assert v.pop()==0 and v==v[::-1]
        done.append((r,p,t,w,v))
    assert done[-1][:4]==(0,0,0,"0")
    g = []
    for i in range(5):
        g.append(v[i]-sum(a*comb(8-2*j,i-j) for j,a in enumerate(g)))
    return tuple(g)

# Along a chain, on a private part of dimension m, a jump p->u has
# q-degree (u-p)*(m-u+2-dim(target trace)). The sum is bounded by
# 2*m+binom(m,2), splitting projection jumps into unit steps.
# A line multiplicity of degree at most one occurs at most once.
# Thus every coefficient has degree <= (6+3)+(8+6)+1 = 24 in q.
Q = sp.Symbol("q")
def poly(a):
    return sp.Poly(a,Q,domain=sp.QQ)

def interpolate(vals):
    basis, result = poly(1), poly(0)
    for k in range(len(vals)):
        result += basis*sp.Rational(vals[0],factorial(k))
        basis *= poly(Q-2-k)
        vals = [b-a for a,b in zip(vals,vals[1:])]
    assert all(v.q==1 for v in result.all_coeffs())
    return result

def positivity(p):
    shifted = p.shift(2)
    signs = [sp.sign(v) for v in shifted.all_coeffs() if v]
    changes = sum(s!=t for s,t in zip(signs,signs[1:]))
    roots = [] if changes==0 else p.intervals(inf=2)
    return (p.degree(), sp.sign(p.eval(2)), changes, roots)

known = {
    "identity": (16777216,754628608,4631646016,5086215468,526097430),
    "translation": (33554432,1814540288,12407743040,14712317952,1615045230),
    "scaling": (25165824,1284584448,8519694528,9899266710,1070571330)
}
for twist in known:
    samples = [gamma(q,twist) for q in range(2,27)]
    assert samples[0]==known[twist]
    G = [interpolate(list(col)) for col in zip(*samples)]
    assert tuple(p.eval(31) for p in G)==gamma(31,twist)
    common = G[0]
    for g in G[1:]:
        common = common.gcd(g)
    e,d,c,b,a = [g.exquo(common) for g in G]
    I = 12*a*e - 3*b*d + c*c
    J = 72*a*c*e + 9*b*c*d - 27*a*d*d - 27*b*b*e - 2*c**3
    disc = (4*I**3-J**2)*sp.Rational(1,27)
    print(twist, "gamma coefficient degrees", [g.degree() for g in G])
    print("common factor:",sp.factor(common.as_expr()))
    print("normalized constant and leading:",sp.factor(e.as_expr()),sp.factor(a.as_expr()))
    print("certificates (q-degree, sign at 2, Descartes variations after q=2+u, roots >=2):")
    for label,p in [("common",common),("constant",e),("leading",a),("quartic discriminant",disc)]:
        print(label,positivity(p))
    print("normalized gamma coefficients ascending; each row in ascending powers of q:")
    for g in [e,d,c,b,a]:
        print(tuple(reversed(g.all_coeffs())))
```
