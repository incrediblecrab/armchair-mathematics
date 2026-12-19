```python
from functools import lru_cache
from math import gcd, prod
import sympy as s

x = s.symbols("x")

def primitive_q(r):
    P = s.Poly(s.legendre(r, x), x)
    Q = s.Poly.from_list([P.nth(i) for i in range(r, -1, -2)], x)
    return Q.clear_denoms(convert=True)[1].primitive()[1]

def squareclass(n):
    n = int(n)
    return (-1 if n < 0 else 1) * prod(
        int(l) for l, e in s.factorint(abs(n)).items() if e % 2
    )

Q = {r: primitive_q(r) for r in range(2, 43)}
# Necessary Frobenius characters for flipping every root pair:
# Q_r splits, and the product of its d roots has character (-1)^d.
conditions = {}
for r, f in Q.items():
    d = f.degree()
    norm = squareclass((-1)**d * f.TC() * f.LC())
    disc = squareclass(f.discriminant())
    conditions[r] = [(norm, d % 2, f"N{r}"), (disc, 0, f"D{r}")]
print("rank, degree, norm squareclass, discriminant squareclass:",
      [(r, Q[r].degree(), conditions[r][0][0], conditions[r][1][0])
       for r in range(2, 15)])

@lru_cache(None)
def support(n):
    return frozenset(s.factorint(abs(n))) | ({-1} if n < 0 else set())

def obstruction(J):
    basis = {}
    for r in J:
        for a, b, label in conditions[r]:
            u, labels = set(support(a)), {label}
            while u:
                k = max(u)
                if k not in basis:
                    basis[k] = (u, b, labels)
                    break
                v, e, tags = basis[k]
                u, b, labels = u ^ v, b ^ e, labels ^ tags
            else:
                if b:
                    return sorted(labels)
    return None

for width in (3, 4, 5, 6, 8, 10, 14):
    failures = [(j, reason) for j in range(2, 44-width)
                if (reason := obstruction(range(j, j+width))) is not None]
    print("character-incompatible windows: width, count, first example",
          width, len(failures), failures[:1])

def all_flipped(f, p):
    # Test f | X^((p-1)/2)+1 by binary powering in F_p[X]/f.
    d, m = f.degree(), (p-1)//2
    coeff = [int(a) % p for a in reversed(f.all_coeffs())]
    inv = pow(coeff[-1], -1, p)
    red = [(-a*inv) % p for a in coeff[:-1]]
    if d == 1:
        return pow(red[0], m, p) == p-1
    def mul(a, b):
        t = [0]*(2*d-1)
        for i, ai in enumerate(a):
            for j, bj in enumerate(b):
                t[i+j] += ai*bj
        for k in range(2*d-2, d-1, -1):
            v = t[k] % p
            for i, ri in enumerate(red):
                t[k-d+i] += v*ri
        return [v % p for v in t[:d]]
    z = [1] + [0]*(d-1)
    y = [0, 1] + [0]*(d-2)
    while m:
        if m & 1:
            z = mul(z, y)
        m >>= 1
        if m:
            y = mul(y, y)
    return z == [p-1] + [0]*(d-1)

windows = {j: tuple(range(j, j+3)) for j in range(2, 9)}
bad, capacity = {}, {}
for j, J in windows.items():
    H = s.Poly(prod(Q[r].as_expr().subs(x, x*x) for r in J), x).sqf_part()
    capacity[j] = H.degree()//2
    assert capacity[j] == sum(Q[r].degree() for r in J)
    bad[j] = prod(s.factorint(abs(int(2 * H.LC() * H.discriminant()))))
    print("window, degree bound, excluded primes:", J, capacity[j],
          sorted(s.factorint(bad[j])))

first = {}
limit = 100000
for p0 in s.primerange(3, limit+1):
    p = int(p0)
    m = (p-1)//2
    char, flips = {}, {}
    for j, J in windows.items():
        if j in first or J[-1] > m or bad[j] % p == 0:
            continue
        admissible = True
        for r in J:
            for a, b, _ in conditions[r]:
                if a not in char:
                    char[a] = pow(a, m, p)
                if char[a] != (p-1 if b else 1):
                    admissible = False
                    break
            if not admissible:
                break
        if not admissible:
            continue
        for r in reversed(J):
            if r not in flips:
                flips[r] = all_flipped(Q[r], p)
            if not flips[r]:
                break
        else:
            first[j] = p

def witness(p):
    m = (p-1)//2
    inv = [0, 1]
    for n in range(2, m+1):
        inv.append(-(p//n)*inv[p % n] % p)
    for c in range(2, p):
        if pow(c, m, p) != p-1:
            continue
        a = b = w = 1
        for r in range(2, m+1):
            a, b = b, (((2*r-1)*(1 if r % 2 else c)*b - (r-1)*a)*inv[r]) % p
            if b == 0:
                break
            w = w*b % p
        else:
            return c, w

for j, J in windows.items():
    if j not in first:
        print("no degree-bound Frobenius through", limit, "for", J)
        continue
    p = first[j]
    hits = {}
    for r in J:
        factors = s.factor_list(Q[r].set_modulus(p))[1]
        hits[r] = sorted((-int(f.TC())*pow(int(f.LC()), -1, p)) % p
                         for f, e in factors if f.degree() == e == 1)
    roots = set().union(*hits.values())
    assert len(roots) == capacity[j] and all(pow(c, (p-1)//2, p) == p-1 for c in roots)
    print("window, least admissible maximizing p, rank:roots, T/m, all-rank (c,W):",
          J, p, hits, (len(roots), (p-1)//2), witness(p))
```
