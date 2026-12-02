```python
import signal
import time
import sympy as s
from sympy.polys import galoistools as gf

try:
    from flint import nmod_poly
except ImportError:
    nmod_poly = None

t = s.symbols("t")
T = s.Poly(t, t, domain=s.ZZ)
one = T**0

def dickson_pair(k):
    if k == 0:
        return 2*one, T
    u, v = dickson_pair(k//2)
    mid = u*v - T
    return (mid, v*v - 2) if k % 2 else (u*u - 2, mid)

def modular_degrees(coeffs, q):
    if nmod_poly is not None:
        f = nmod_poly([v % q for v in reversed(coeffs)], q)
        return sorted(g.degree() for g, e in f.factor()[1] for _ in range(e))
    K = s.ZZ
    f = gf.gf_monic([K(v % q) for v in coeffs], q, K)[1]
    if len(gf.gf_gcd(f, gf.gf_diff(f, q, K), q, K)) > 1:
        return None
    return sorted(d for block, d in gf.gf_ddf_zassenhaus(f, q, K)
                  for _ in range((len(block)-1)//d))

def investigate_split(p):
    def phi(d):
        return s.Poly(s.cyclotomic_poly(d, t, polys=True), t, domain=s.ZZ)
    F = phi(4*p) + phi(6*p)
    C, H, orders = one, F, []
    for d in sorted(set(s.divisors(p*p-1)) | set(s.divisors(p*p+1))):
        if s.totient(d) > H.degree():
            continue
        D = phi(d)
        while H.rem(D).is_zero:
            C, H = C*D, H.exquo(D)
            orders.append(d)
    unit, factors = H.factor_list()
    product = one*unit
    for g, e in factors:
        assert not (g.LC() == 1 and g.is_cyclotomic)
        product *= g**e
    assert C*product == F
    print("base factorization", p, "cyclotomic orders", orders, "content", unit,
          "remainder degrees/multiplicities", [(g.degree(), e) for g, e in factors],
          flush=True)
    if sum(e for g, e in factors) >= 2:
        U = factors[0][0]
        V = H.exquo(U)
        assert C*U*V == F
        print("COUNTEREXAMPLE", (4*p, 6*p), "C orders", orders,
              "U descending", U.all_coeffs(), "V descending", V.all_coeffs(), flush=True)
        return True
    return False

class OutOfTime(Exception):
    pass

def stop(*_):
    raise OutOfTime

signal.signal(signal.SIGALRM, stop)
deadline = time.monotonic() + 275
certified, unfinished = [], []
for p in [127, *s.primerange(157, 1000)]:
    left = deadline - time.monotonic()
    if left < 3:
        break
    signal.setitimer(signal.ITIMER_REAL, min(left, 40))
    try:
        # F(x) = x^(p-1) G(x+1/x), D_p(x+1/x) = x^p+x^(-p).
        D, _ = dickson_pair(p)
        G = ((2*T-1)*D-T).exquo(T*(T-1))
        n = G.degree()
        assert n == p-1 and G.LC() == 2 and G.content() == 1
        coeffs = list(map(int, G.all_coeffs()))
        possible = (1 << (n+1)) - 1
        witnesses = []
        for q in s.primerange(3, 80):
            ds = modular_degrees(coeffs, q)
            if ds is None:
                continue
            assert sum(ds) == n
            bits = 1
            for d in ds:
                bits |= bits << d
            if (possible & bits) != possible:
                witnesses.append((q, ds))
                possible &= bits
            if possible == 1 + (1 << n):
                break
        if possible != 1 + (1 << n):
            if investigate_split(p):
                break
        else:
            # At t=-2 and t=-2*cos(pi/p), D_p is respectively -2 and +2.
            # G changes sign between them, so an irreducible G has a real
            # conjugate with t^2-4<0. The reciprocal pullback is irreducible.
            certified.append(p)
            if p == 127 or len(certified) == 2:
                print("degree-intersection certificate", p, witnesses, flush=True)
    except OutOfTime:
        unfinished.append(p)
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)

print("irreducible base sums by trace certificates:", certified)
print("time-limited bases, not counted:", unfinished)
```
