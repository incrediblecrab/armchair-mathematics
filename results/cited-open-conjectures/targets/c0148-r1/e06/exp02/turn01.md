```python
from itertools import permutations, product
from sympy import Poly, ZZ, symbols, factor

q = symbols("q")
X = Poly(q, q, domain=ZZ)
one = X**0
zero = 0 * X
delta = (3, 2, 1, 0)
perms = [(p, (-1)**sum(p[i] < p[j] for i in range(4) for j in range(i+1, 4)))
         for p in permutations(delta)]

def test(h):
    mu = (3*h, 2*h, h, 0)
    lam = (3*h-2, 2*h, h, 2)
    interval = [(3*h-a, 2*h+a-b, h+b-c, c)
                for a, b, c in product(range(3), repeat=3)]
    interval_set = set(interval)
    assert all(v == tuple(sorted(v, reverse=True)) for v in interval)
    B = sum((i+1)*v for i, v in enumerate(mu))
    # r = h(leg+1) - arm, directly from (1.1).
    rs = [h*(1+sum(v >= j for v in mu[i+1:]))-(width-j)
          for i, width in enumerate(mu) for j in range(1, width+1)]
    assert sorted(rs) == sorted(list(range(1, h+1))*6)
    top = X**(B*h-sum(rs))
    for r in rs:
        top *= X**r-one

    # M[v] is [m_v] q^(Bh) J_mu, before division by (q-1)^|mu|.
    M = {mu: top}
    powers = [X**j for j in range(6*h+1)]
    for eta in interval[1:]:
        rhs = zero
        for p, sign in perms:
            beta = tuple(eta[i]+delta[i]-p[i] for i in range(4))
            v = tuple(sorted(beta, reverse=True))
            if v not in interval_set:
                continue
            # This is the x^(eta+delta) equation of q^(3h) Delta (D-4)J=0.
            entry = sum((powers[3*h+beta[i]-h*p[i]] for i in range(4)),
                        -4*powers[3*h])
            if p == delta:
                diag = entry
            else:
                assert v in M and v != eta
                rhs -= sign * entry * M[v]
        assert not diag.is_zero
        M[eta] = rhs.exquo(diag)

    # Alternant extraction isolates s_lam, including when monomial parts repeat.
    numerator = zero
    for p, sign in perms:
        beta = tuple(lam[i]+delta[i]-p[i] for i in range(4))
        v = tuple(sorted(beta, reverse=True))
        numerator += sign * M.get(v, zero)
    divisor = (X-one)**sum(mu)
    F = numerator.exquo(divisor)
    leading = top.exquo(divisor)
    coeffs = sorted((e, int(c)) for (e,), c in F.terms() if c)
    neg = [(e, c) for e, c in coeffs if c < 0]
    print("h, mu, lambda, interval size:", h, mu, lam, len(M))
    if not coeffs:
        print("target identically zero")
        return
    lo, hi = coeffs[0][0], coeffs[-1][0]
    print("support endpoints, nonzero count, negative count:", lo, hi, len(coeffs), len(neg))
    print("endpoint coefficients, value at 1:", coeffs[0][1], coeffs[-1][1], F.eval(1))
    if neg:
        print("first negative (degree, exact coefficient):", neg[0])
    # Compact exact certificate: target divided by the known leading coefficient.
    vtop = leading.terms()[-1][0][0]
    a, b = F.exquo(X**lo), leading.exquo(X**vtop)
    g = a.gcd(b)
    print("target/leading = q^shift * numerator/denominator:")
    print(lo-vtop, factor(a.exquo(g).as_expr()), factor(b.exquo(g).as_expr()), flush=True)

for h in (4, 5, 6):
    test(h)
```
