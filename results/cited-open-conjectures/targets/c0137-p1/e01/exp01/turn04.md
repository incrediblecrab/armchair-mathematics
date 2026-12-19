```python
import sympy as s
from math import gcd

# For monic reciprocal F with constant 1, S_F(n) = sum(alpha**n)
# satisfies -z F'(z)/F(z) = sum_{n>=1} S_F(n) z^n.
def traces(coeff, limit):
    terms = [(i, a) for i, a in coeff.items() if i and a]
    S = [0]*(limit+1)
    for n in range(1, limit+1):
        S[n] = -n*coeff.get(n, 0) - sum(a*S[n-i] for i, a in terms if i < n)
    return S

# If R is irreducible and alpha = beta^q in Q(alpha), then beta is
# integral and Q(beta) = Q(alpha). Thus S_R(j) = S_beta(q*j).
# For every monic integral polynomial, S(n) = sum_{d|n} d*c_d with
# c_d integral, by the formal Euler product of its reversed polynomial.
# Necessarily S_R(q*j)-S_R(j) is divisible by q^(2+v_q(j)).
def required_modulus(q, j):
    m = q*q
    while j % q == 0:
        m *= q
        j //= q
    return m

x, t = s.symbols("x t")
k = (t+1)/2

# With F=(1+x)(1+x^p), expand -log A = -log F +
# sum_{i>=1} x^(ki)/(i*F^i). Only i<=1 contributes at n=p,
# and only i<=3 at n=2p. Below w=(-1)^k. For S(2p) the
# coefficients from F^-1, F^-2, F^-3 are 2*w, p, w*binom(k,2).
for w in (-1, 1):
    diff1 = -t - t*w
    diff2 = s.factor(t + 2*t*(2*w + t/2 + w*k*(k-1)/6))
    print("(-1)^k =", w, "S_A(p)-S_A(1) =", diff1,
          "S_A(2p)-S_A(2) =", diff2)
    if w == -1:
        assert s.expand(diff2 + t*(t-5)*(t-7)/12) == 0

def ramanujan(d, j):
    h = d//gcd(d, j)
    return int(s.mobius(h)*s.totient(d)//s.totient(h))

count = 0
for p in s.primerange(7, 2001):
    k = (p+1)//2
    eps = p % 24 in (5, 19)
    SA = traces({0:1, 1:1, k:-1, p:1, p+1:1}, 2*p)
    def SR(j):
        return SA[j] - ramanujan(3, j) - eps*ramanujan(12, j)
    # First two obstructions use only S_A(j)=(-1)^j for j<k.
    # For q=p the cyclotomic traces cancel since p is coprime to 12.
    cases = [(2, 2 if eps else 1, 4 if eps else 2),
             (3, 1, -3),
             (p, 1, -2*p) if p % 4 == 3 else
             (p, 2, -p*(p-5)*(p-7)//12)]
    results = []
    for q, j, expected in cases:
        delta = SR(q*j)-SR(j)
        mod = required_modulus(q, j)
        assert delta == expected and delta % mod != 0, (p, q, j, delta, mod)
        results.append((q, j, delta, mod))
    if p in (7, 11, 19, 29, 401, 1999):
        print("p =", p, "(q,j,exact trace difference,required modulus):", results)
    count += 1
print("Independently checked by integer Newton sums:", count, "primes, 7 <= p <= 2000.")
print("Symbolic obstruction for p=1 mod 4: 12*delta/p = -(p-5)(p-7), nonzero mod p for p>7.")
print("Hence for every prime p>=7, conditional only on base R irreducible, none of 2,3,p can split the tower.")
```
