```python
from itertools import chain
from time import monotonic
import sympy as s

x = s.symbols("x")
def P(f):
    return s.Poly(f, x, domain=s.ZZ)

def lift(f, k):
    return s.Poly.from_dict({(i*k,): c for (i,), c in f.terms()}, x, domain=s.ZZ)

C = {d: P(s.cyclotomic_poly(d, x)) for d in range(1, 26)}

def obstruction(p, H, r):
    # A simple root t lifts to Q_q. An integral r-th root there would
    # reduce to an r-th root of t in F_q.
    k = (p+1)//2
    coeff = list(map(int, H.all_coeffs()))
    tried = 0
    for q in range(r+1, 50001, r):
        if not s.isprime(q):
            continue
        tried += 1
        for t in range(2, q):
            u, v = pow(t, p, q), pow(t, k, q)
            if ((1+t)*(1+u)-v) % q:
                continue
            if (t*(1+u) + p*(1+t)*u - k*v) % q == 0:
                continue
            z = pow(t, (q-1)//r, q)
            if z == 1:
                continue
            h = 0
            for c in coeff:
                h = (h*t+c) % q
            if h == 0:
                return q, t, z
        if tried == 80:
            break
    return None

start = monotonic()
for p in chain([31], (p for p in s.primerange(5, 102) if p != 31)):
    N = P((1+x)*(1+x**p)-x**((p+1)//2))
    H, removed = N, []
    for d, c in C.items():
        while H.rem(c).is_zero:
            H = H.exquo(c)
            removed.append(d)
    if p == 31:
        W = P(s.cyclotomic_poly(279, x) + s.cyclotomic_poly(558, x))
        stripped = 2*lift(H, 6)
        cycl = lift(N.exquo(H*C[3]), 6)
        assert W == cycl*stripped
        print("279,558: degree", W.degree(), "cyclotomic product", cycl.as_expr(),
              "stripped=2H(x^6), H =", H.as_expr(), flush=True)
    unit, fs = H.factor_list()
    assert unit == 1
    print("p", p, "removed", removed, "H factor degrees/multiplicities",
          [(f.degree(), e) for f, e in fs], flush=True)
    if not fs:
        continue
    if sum(e for f, e in fs) > 1:
        f = fs[0][0]
        print("SPLIT at", (3*p, 6*p), "stripped factors",
              lift(f, 2).as_expr(), (2*lift(H.exquo(f), 2)).as_expr(), flush=True)
        break
    print("  (r,q,t,t^((q-1)/r) mod q):",
          [(r, obstruction(p, H, r)) for r in (2, 3, p)], flush=True)
    if monotonic()-start > 215:
        print("Stopped after completed prime", p, flush=True)
        break
```
