```python
import sympy as s
from math import comb

h = s.symbols("h")
Q = s.Rational
half = Q(1, 2)

def positive_on_half(expr):
    # Prove strict positivity on (0, 1/2], allowing a zero or pole at 0.
    num, den = s.fraction(s.cancel(expr))
    assert (num / den).subs(h, half) > 0
    for v in (num, den):
        f = s.Poly(v, h, domain=s.QQ)
        while f.eval(0) == 0:
            f = f.exquo(s.Poly(h, h, domain=s.QQ))
        if f.degree() > 0:
            assert f.count_roots(0, half) == 0

for n in (4, 6):
    k, r, ell = n-1, 1-h, n-h
    beta = Q(n*comb(n, n//2), 2**n)
    g = beta**2
    D = n-ell**2/n
    atoms = []
    for j in range(k+1):
        v = 2*j-k+r
        z = v if v.subs(h, half) > 0 else -v
        positive_on_half(z)
        atoms.append((z, Q(comb(k,j), 2**k)))
    atoms.sort(key=lambda t: t[0].subs(h,half))
    for (a,_),(b,_) in zip(atoms,atoms[1:]):
        positive_on_half(b-a)
    assert atoms[0][0] == h and atoms[1][0] == 2-h
    assert s.expand(sum(z*w for z,w in atoms)) == beta

    p = atoms[0][1]
    B, C = p*h**2, beta-p*h
    T = D-B
    tau = s.cancel(T/C)
    V = s.cancel(p*tau**2-B)
    u = s.cancel(V/D)
    q = s.cancel(1/(1+u))
    J1, J2 = n*q, s.cancel((1-q)*n+(2*q-1)*ell)
    R2 = s.cancel(D*(C+p*tau)**2/(D+V))
    gap = s.factor(R2-g)
    assert s.cancel(gap-p*(D-beta*h)**2/T) == 0

    tests = {"D": D, "C": C, "D-B": T, "tau-first": tau-h,
             "second-tau": 2-h-tau, "u": u, "1-u": 1-u,
             "J1-beta^2": J1-g, "J2-beta^2": J2-g, "R^2-beta^2": gap}
    for expr in tests.values():
        positive_on_half(expr)
    print("n =", n, "; all strict signs certified on 0 < h <= 1/2:",
          ", ".join(tests))
    print("R^2-beta^2 =", gap,
          "; limit of (R^2-beta^2)/h at 0 =", s.limit(gap/h,h,0))

    # Independently evaluate both bounds from the original atoms at h=1/2.
    at = lambda v: s.cancel(v).subs(h,half)
    t, d, uu, qq = map(at,(tau,D,u,q))
    obs = [(at(z),w) for z,w in atoms]
    assert sum(w*max(0,t*t-z*z) for z,w in obs) == uu*d
    huber = sum(w*(z+max(0,t-z)**2/(2*t)) for z,w in obs)
    score_sq = qq*(huber+uu*d/(2*t))**2
    assert score_sq == at(R2)
    print("h=1/2:", dict(ell=at(ell), atoms=obs, D=d, p=p, B=at(B), C=at(C),
          tau=t, u=uu, q=qq, Jensen_squared=min(at(J1),at(J2)),
          R_squared=score_sq, beta_squared=g, excess=score_sq-g), flush=True)
```
