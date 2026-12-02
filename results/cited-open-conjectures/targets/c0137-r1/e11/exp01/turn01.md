```python
from collections import Counter
from itertools import combinations
from math import comb
from sympy import Poly, cyclotomic_poly, isprime, primerange, symbols

x = symbols("x")

def autocorrelation(E):
    # Positive lags; lag zero is 2^2 + 6 = 10 for every support tested.
    R = Counter({e: 2 for e in E})
    R.update(v - u for u, v in combinations(sorted(E), 2))
    return R

def test(p, q, a=2, b=2):
    l, h = p**(a-1), q**(b-1)
    P, Q = p*l, q*h
    E = tuple(sorted((l, h, P, Q, P+h, Q+l)))
    assert len(set(E)) == 6 and E[0] > 0
    R = autocorrelation(E)
    assert sum(R.values()) == 27
    eligible = sorted(e for e, count in R.items() if count >= 2)
    matches = [T for T in combinations(eligible, 6) if autocorrelation(T) == R]
    assert E in matches
    others = [T for T in matches if T != E]
    if others:
        print("NONTRIVIAL MATES", (p, q, a, b), E, others)
        if isprime(p) and isprime(q):
            S = Poly(cyclotomic_poly(P, x) + cyclotomic_poly(Q, x), x, domain="QQ")
            gap = abs((P-l) - (Q-h))
            assert gap > 0
            C = S.gcd(Poly(x**gap - 1, x, domain="QQ"))
            H = S.exquo(C)
            unit, factors = H.factor_list()
            assert all(not f.is_cyclotomic for f, _ in factors)
            print("ORIGINAL INDICES", P, Q, "STRIPPED PRODUCT", C.as_expr(),
                  "REMAINDER UNIT", unit, "EXACT FACTORS",
                  [(f.as_expr(), k) for f, k in factors])
    return len(eligible), comb(len(eligible), 6), len(others)

def bounded_powers(p, bound):
    a, power = 2, p
    while power <= bound:
        yield a
        a, power = a + 1, power*p

print("Rows: (p,q,a,b), eligible lags, supports compared, nontrivial matches")
totals = Counter()

def record(group, p, q, a=2, b=2):
    k, tested, hits = test(p, q, a, b)
    print(group, (p, q, a, b), k, tested, hits,
          "" if isprime(q) else "(composite q: support test only)")
    totals[group, "cases"] += 1
    totals[group, "simultaneous primes"] += int(isprime(q))
    totals[group, "supports"] += tested
    totals[group, "nontrivial"] += hits

for p in (3, 5):
    for q in primerange(p+1, 2*(p+1)+1):
        for b in bounded_powers(q, 2*(p+1)):
            for a in bounded_powers(p, 2*(q+1)):
                record("small", p, q, a, b)

for name, s, t in (("p+2", 1, 2), ("2p-1", 2, -1), ("2p+1", 2, 1)):
    for p in primerange(7, 42):
        record(name, p, s*p+t)
    p = next(p for p in primerange(42, 1000) if isprime(s*p+t))
    record("generic "+name, p, s*p+t)

    # Coefficient triples (constant, linear, quadratic) for the six exponents.
    forms = [(0,1,0), (t,s,0), (0,0,1), (t*t,2*s*t,s*s),
             (t,s,1), (t*t,2*s*t+1,s*s)]
    assert sorted(c+b*p+a*p*p for c,b,a in forms) == sorted(
        (p, s*p+t, p*p, (s*p+t)**2, p*p+s*p+t, (s*p+t)**2+p))
    B = max(abs(z) for f in forms for z in f)
    assert 8*B <= 40
    print("generic stability:", name, "representative", p,
          "comparison coefficient bound", 8*B,
          "Cauchy root bound", 1+8*B)

for group in sorted({g for g, _ in totals}):
    print("TOTAL", group, {key: totals[group, key] for key in
          ("cases", "simultaneous primes", "supports", "nontrivial")})
```
