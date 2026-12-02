```python
from collections import Counter
from fractions import Fraction as F
from sympy import Poly, cyclotomic_poly, primerange, symbols

# For d = 4(q-1), compare V = q/4 (log log d / log d)^3
# with U = log(7 sqrt(d+1)). Certify the endpoint using rational bounds.
def exp_bounds(x):
    term = total = F(1)
    for k in range(1, 49):
        term *= x / k
        total += term
    first_omitted = term * x / 49
    return total, total + first_omitted / (1 - x / 50)

d0 = 11996
assert exp_bounds(F(9))[1] < d0
assert exp_bounds(F(19, 2))[0] > d0 + 1
assert exp_bounds(F(21, 10))[1] < 9
assert exp_bounds(F(2))[0] > 7
v_lower = 750 * (F(21, 10) / F(19, 2))**3
u_upper = 2 + F(19, 4)
assert v_lower > u_upper
# d log(V/U) / d log d > d/(d+4) - 4/log d >= d0/(d0+4) - 4/9.
growth_lower = F(d0, d0 + 4) - F(4, 9)
assert growth_lower > 0
print("q=3000: V >", v_lower, "; U <", u_upper,
      "; uniform log-ratio derivative >", growth_lower)

x = symbols("x")
phi15 = Poly(cyclotomic_poly(15, x), x)
phi_terms = [(i, int(phi15.nth(i))) for i in range(9) if phi15.nth(i)]

def numerator(q):
    # P(Y)=(1-Y^15)E_q(Y). Extract the even part of
    # Phi_15(x^q)(1+x^15)(1+x+x^2)(1-x^5), with Y=x^2.
    p = Counter()
    for i, a in phi_terms:
        for h in (0, 15):
            for b in (0, 1, 2):
                for c, sign in ((0, 1), (5, -1)):
                    e = i*q + h + b + c
                    if e % 2 == 0:
                        p[e//2] += a*sign
    return {i: a for i, a in p.items() if a}

def screen(q, max_j=12):
    p = numerator(q)
    assert p[0] == 1
    terms = sorted((i, a) for i, a in p.items() if i)
    mod = q*q
    u = [0]  # coefficients of -Y P'(Y)/P(Y)
    for k in range(1, max_j*q + 1):
        v = -k*p.get(k, 0)
        for i, a in terms:
            if i > k:
                break
            v -= a*u[k-i]
        u.append(v % mod)
        if k % q == 0:
            j = k//q
            # E_q is reciprocal, so -Y E_q'/E_q gives its root power sums.
            sj = (u[j] - 15*(j % 15 == 0)) % mod
            sqj = (u[k] - 15*(k % 15 == 0)) % mod
            delta = (sqj - sj) % mod
            assert delta % q == 0
            if delta:
                return j, sj, sqj, delta//q
    return None

primes = list(primerange(7, 3000))
rows = {q: screen(q) for q in primes}

# Independent check directly from the defining cyclotomic polynomial.
for q in primes[:8]:
    phi = Poly(cyclotomic_poly(15*q, x), x)
    a = [int(phi.nth(2*i)) for i in range(4*(q-1)+1)]
    assert a == a[::-1]
    p = numerator(q)
    assert all(p.get(i, 0) == (a[i] if i < len(a) else 0)
               - (a[i-15] if 0 <= i-15 < len(a) else 0)
               for i in range(len(a)+15))
    if rows[q] is not None:
        j, sj, sqj, _ = rows[q]
        s = [0]
        for k in range(1, q*j+1):
            t = k*a[k] if k < len(a) else 0
            s.append((-t-sum(a[i]*s[k-i]
                             for i in range(1, min(k, len(a))))) % (q*q))
        assert (s[j], s[q*j]) == (sj, sqj)

print("primes:", len(primes), "; first-witness counts:",
      sorted(Counter(r[0] for r in rows.values() if r).items()))
print("survivors through j=12:", [q for q, r in rows.items() if r is None])
print("(q,j,S_j mod q²,S_qj mod q²,(difference/q) mod q):")
for q, r in rows.items():
    if r and (q in primes[:8] or q == primes[-1] or r[0] > 1):
        print((q, *r))
```
