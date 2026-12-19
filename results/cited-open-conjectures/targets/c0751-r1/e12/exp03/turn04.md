```python
from collections import Counter
from itertools import count
from sympy import Poly, isprime, primerange, symbols

# The nonresidue type had one quadratic survivor. Reconstruct its matching
# at c=-1 and test the actual characteristic-zero cosine equations.
def det3(a, b, c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1])
            - a[1]*(b[0]*c[2]-b[2]*c[0])
            + a[2]*(b[0]*c[1]-b[1]*c[0]))

def minor(p, pairs, q):
    # Specialization Z[zeta_p] -> F_q, zeta_p -> w of exact order p.
    w = next(v for g in range(2, q)
             if (v := pow(g, (q-1)//p, q)) != 1)
    assert pow(w, p, q) == 1
    chosen, basis, labels = [], {}, []
    for r, s in pairs:
        x = (pow(w, r, q) + pow(w, p-r, q)) % q
        y = (pow(w, s, q) + pow(w, p-s, q)) % q
        row = tuple((pow(x, j, q)-pow(y, j, q)) % q for j in (1, 2, 3))
        v = list(row)
        for j in range(3):
            if not v[j]:
                continue
            if j in basis:
                a = v[j]
                v = [(u-a*t) % q for u,t in zip(v, basis[j])]
            else:
                inv = pow(v[j], -1, q)
                basis[j] = [u*inv % q for u in v]
                chosen.append(row)
                labels.append((r,s))
                break
        if len(chosen) == 3:
            d = det3(*chosen) % q
            assert d
            return w, labels, chosen, d
    return None

primes = [p for p in primerange(79, 4944) if p % 16 == 15]
first_success = Counter()
rejected, unresolved = [], []
for p in primes:
    I = {i*i % p for i in range((p+1)//2)}
    radius = {r*r % p: r for r in range(1, (p+1)//2)
              if (-1+r) % p in I and (-1-r) % p in I}
    B = set(radius)
    b0 = min(B)
    sums = [s for t in sorted(B-{b0}) if
            all((s-u) % p in B and (s-u) % p != u for u in B)
            for s in []] if False else []
    for t in B-{b0}:
        s = (b0+t) % p
        if all((s-u) % p in B and (s-u) % p != u for u in B):
            sums.append(s)
    assert sums == [1]
    pairs = [(radius[b], radius[(1-b) % p])
             for b in sorted(B) if b < (1-b) % p]
    assert 2*len(pairs) == (p+1)//8
    for attempt, q in enumerate((k*p+1 for k in count(2,2) if isprime(k*p+1)), 1):
        cert = minor(p, pairs, q)
        if cert:
            rejected.append(p)
            first_success[attempt] += 1
            if p == 79:
                print("p=79; c=-1, radius pairs for x^2-x:", pairs)
                print("q, order-p root, pivot pairs, minor rows, determinant mod q:",
                      q, *cert)
            break
        if attempt == 5:
            unresolved.append(p)
            break
print("unique nonresidue quadratics x^2-x tested:", len(primes),
      "matching exclusions:", len(rejected),
      "first successful split prime (ordinal):", sorted(first_success.items()),
      "unresolved:", unresolved)

# Uniform rank certificate for the paired-center test, independent of prime bound.
# On the half of primitive roots where the nonresidue mask evaluates to 0,
# the three columns are the sparse Laurent remainders from run 2.
X = symbols('X')
for sign in (1, -1):
    C = [(-2,-1,2,3), (-3,-1,3,5),
         (-3,-1,5,7) if sign == 1 else (-7,-3,1,5)]
    shift = -min(min(v) for v in C)
    P = [Poly(sum(X**(j+shift) for j in v), X, modulus=2) for v in C]
    g = P[0].gcd(P[1]).gcd(P[2])
    quot = [v.exquo(g) for v in P]
    assert all(not sum((quot[j] for j in range(3) if m>>j & 1),
                       Poly(0,X,modulus=2)).is_zero for m in range(1,8))
    print("chi(3), monomial shift, common divisor, reduced degree bound:",
          sign, shift, g.as_expr(), max(v.degree() for v in quot))
```
