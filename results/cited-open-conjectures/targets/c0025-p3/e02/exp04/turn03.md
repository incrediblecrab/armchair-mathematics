```python
from collections import Counter
from functools import reduce
from math import lcm
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form, smith_normal_form

q = sp.symbols("q")
I = sp.eye(4)
C = 2*I
for i in (0, 2, 3):
    C[1,i] = C[i,1] = -1
S = [I - I[:,i]*C[i,:] for i in range(4)]
tau = I[:,[2,1,3,0]]

def group(generators):
    el = [I]
    seen = {tuple(I)}
    for g in el:
        for s in generators:
            u = g*s
            if tuple(u) not in seen:
                el.append(u)
                seen.add(tuple(u))
    return el

W = group(S)
V = group([S[i] for i in (0,2,3)])
conj = [(w, w.inv()) for w in W]
seen, types, B = set(), [], []
levi = {tuple(v*tau) for v in V}
for w in W:
    a = w*tau
    if tuple(a) in seen:
        continue
    orbit = {tuple(v*a*z) for v,z in conj}
    hit = not orbit.isdisjoint(levi)
    if hit:
        B.extend(sp.Matrix(4,4,b) for b in orbit)
    types.append((a, len(orbit), hit))
    seen.update(orbit)
assert len(seen) == 192 and len(B) == 64

def hnf(M):
    return sp.ImmutableMatrix(hermite_normal_form(M))

def join(L, M):
    return hnf(L.row_join(M))

def index4(L):
    assert L.shape == (4,4)
    return int(sp.prod(L[i,i] for i in range(4)))

def determinant_polynomial(A):
    if A.rows == 0:
        return sp.S.One
    # det(qA-I), up to a constant sign chosen positive for q > 1.
    co = A.charpoly().all_coeffs()
    f = sum(c*q**i for i,c in enumerate(co))
    return sp.expand(sp.sign(f.subs(q,2))*f)

def count_on_lattice(L, A):
    # On M=Z^4/L the cokernel size of qA-I is the product of those on
    # the torsion subgroup and the free quotient: qA-I is injective on the latter.
    rank = L.cols
    U = L
    for i in range(4):
        z = U.row_join(I[:,i])
        if z.rank() > U.cols:
            U = z
    R = U.inv()*A*U
    assert R[rank:,:rank].is_zero_matrix
    f = determinant_polynomial(R[rank:,rank:])
    sm = smith_normal_form(L, domain=sp.ZZ)
    period = abs(int(sm[rank-1,rank-1])) if rank else 1
    # The endomorphism on torsion depends only on q modulo its exponent.
    factors = []
    for r in range(period):
        t = 2 + (r-2) % period
        n = index4(join(L, t*A-I))
        d = int(f.subs(q,t))
        assert n % d == 0
        factors.append(n//d)
    return period, f, factors

Z = sp.ImmutableMatrix(4,0,[])
terms = []
for a,n,hit in types:
    A = a.T
    d = determinant_polynomial(A)
    if hit:
        print("Levi:", n, sp.factor(d), "outside = 0")
        continue
    # In T_a, ax=q^{-1}x. Thus annihilating the rows of b-a is
    # equivalent to annihilating their entire A-stable column lattice.
    stable = set()
    for b in B:
        L = hnf((b-a).T)
        while True:
            K = join(L, A*L)
            if L == K:
                break
            L = K
        stable.add(L)
    minimal = []
    for L in stable:
        if not any(M != L and M.cols <= L.cols and join(M,L) == L for M in stable):
            minimal.append(L)
    coeff = {Z: 1}
    for L in minimal:
        c = Counter(coeff)
        for M,v in coeff.items():
            c[join(M,L)] -= v
        coeff = {M:v for M,v in c.items() if v}
    data = [(v, *count_on_lattice(M,A)) for M,v in coeff.items()]
    period = lcm(*(p for v,p,f,u in data))
    polys = [sp.expand(sum(v*f*u[r%p] for v,p,f,u in data)) for r in range(period)]
    terms.append((n,d,polys))
    print("multiplicity", n, "torus size", sp.factor(d),
          "minimal lattices", len(minimal), "period", period,
          "outside by residue", [str(sp.factor(z)) for z in polys], flush=True)

period = lcm(*(len(poly) for n,d,poly in terms))
print("all-q period:", period)
for r in range(period):
    delta = sp.factor(sum(n*polys[r%len(polys)]/(192*d) for n,d,polys in terms))
    first = 2+(r-2)%period
    print("residue", r, "first", first, "first delta", delta.subs(q,first),
          "limit", sp.limit(delta,q,sp.oo))
    # A positive numerator and denominator after shifting prove the sign on a ray.
    for name, expr in [("above target", delta-sp.Rational(89,325)),
                       ("derivative", delta.diff(q))]:
        num,den = sp.fraction(sp.cancel(expr))
        u = sp.Poly(num.subs(q,q+first),q)
        v = sp.Poly(den.subs(q,q+first),q)
        if v.LC() < 0:
            u,v = -u,-v
        print(name, "shift", first, "min numerator/denominator coefficients",
              min(u.all_coeffs()), min(v.all_coeffs()), flush=True)
```
