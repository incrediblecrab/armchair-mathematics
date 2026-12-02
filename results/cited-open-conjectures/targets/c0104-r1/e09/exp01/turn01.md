```python
from functools import cache
from itertools import permutations
from math import factorial, prod
import sympy as s

# Normalize a+b=1, h=ab; restore (a+b)^(R+2) in the final layer.
z, r, h = s.symbols("z r h")
parts = [(), (1,), (2,), (1,1), (3,), (2,1), (1,1,1),
         (4,), (3,1), (2,2), (2,1,1), (1,1,1,1)]

# Power-sum polynomials: a tuple indexes a product of traces, with p_0=r.
def add(*polys):
    out = {}
    for p in polys:
        for k, v in p.items():
            out[k] = out.get(k, 0) + v
    return {k:v for k,v in out.items() if v}
def scale(p, c):
    return {k:c*v for k,v in p.items() if c*v}
def mul(p, q):
    out = {}
    for i, x in p.items():
        for j, y in q.items():
            k = tuple(sorted(i+j))
            out[k] = out.get(k, 0) + x*y
    return {k:v for k,v in out.items() if v}
one = {():s.S.One}

@cache
def complete(n):
    if n < 0: return {}
    if n == 0: return one
    return scale(add(*(mul({(i,):1}, complete(n-i))
                       for i in range(1,n+1))), s.Rational(1,n))

@cache
def schur(lam):
    out = {}
    for perm in permutations(range(len(lam))):
        term = one
        for i,j in enumerate(perm):
            term = mul(term, complete(lam[i]-i+j))
        inv = sum(x>y for i,x in enumerate(perm) for y in perm[i+1:])
        out = add(out, scale(term, (-1)**inv))
    return out

# Gaussian Hermite ensemble, covariance E[M_ij M_kl]=delta_il delta_jk.
# Pair the first matrix entry: split its trace or join another trace.
@cache
def wick(k):
    if not k: return s.S.One
    if sum(k)%2: return s.S.Zero
    n, tail = k[0], k[1:]
    if n == 0: return r*wick(tail)
    out = sum(wick(tuple(sorted((i,n-2-i)+tail))) for i in range(n-1))
    for j,m in enumerate(tail):
        out += m*wick(tuple(sorted((n+m-2,)+tail[:j]+tail[j+1:])))
    return s.expand(out)

# Monic probabilists' Hermites convert y^k exp(y^2/2) into a density
# perturbation He_k(z) against the standard Gaussian.
he = [s.S.One, z]
for k in range(1,12):
    he.append(s.expand(z*he[-1]-k*he[-2]))

def cumulant(m, H):
    return (m//2 if m%2==0 else 1)*prod(
        j*(m-j)+(m-2*j)**2*H for j in range(1,(m+1)//2))

def cores(H):
    # E_j(z)=[t^j]exp(sum_{m>=3} c_m z^m t^(m-2)/m!)
    E = [s.S.One]
    for j in range(1,5):
        E.append(s.expand(sum(i*s.Rational(cumulant(i+2,H),factorial(i+2))
                              *z**(i+2)*E[j-i] for i in range(1,j+1))/j))
    w = [sum(v*he[k] for (k,),v in s.Poly(e,z).terms()) for e in E]
    # log of single-eigenvalue density correction; then sum over eigenvalues
    logw = [s.S.Zero]
    for j in range(1,5):
        logw.append(s.expand(w[j]-sum(i*logw[i]*w[j-i]
                                      for i in range(1,j))/j))
    traces = [{}]+[{(k,):v for (k,),v in s.Poly(p,z).terms() if v}
                    for p in logw[1:]]
    W = [one]
    for j in range(1,5):
        W.append(add(*(scale(mul(traces[i],W[j-i]),s.Rational(i,j))
                       for i in range(1,j+1))))
    out = {}
    for lam in parts:
        integrand = mul(schur(lam),W[4-sum(lam)])
        core = sum(v*wick(k) for k,v in integrand.items())
        content = prod(r+j-i for i,row in enumerate(lam) for j in range(row))
        out[lam] = s.cancel(core/content)
        assert s.denom(out[lam]).is_Integer
    return out

# Degree in h is <=4: c3 and c4 are linear, c5 and c6 quadratic,
# and the t-weight of c_m is m-2.
values = [cores(i) for i in range(5)]
for lam in parts:
    q = s.Poly(s.interpolate([(i,values[i][lam]) for i in range(5)],h),h)
    print(lam, "core / (F * content product), ascending h coefficients:",
          [s.factor(q.nth(j)) for j in range(q.degree()+1)] if q else [0])
```

