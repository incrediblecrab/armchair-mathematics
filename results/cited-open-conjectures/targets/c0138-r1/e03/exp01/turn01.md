```python
from collections import Counter
from fractions import Fraction
from functools import cache
from math import gcd, isqrt
from sympy import integer_nthroot

LIMIT = 10**18
Ds = (2, 3, 7, 11)
primes = [n for n in range(2, 98) if n not in (3, 5)
          and all(n % t for t in range(2, isqrt(n) + 1))]

def powers(l):
    x, e = 1, 0
    while x <= LIMIT:
        yield x, e
        x, e = x*l, e+1

qs = {}
for ell in primes:
    for b, j in powers(ell):
        for a, i in powers(3):
            q = a*b
            if q > LIMIT:
                break
            if q > 1:
                qs[q] = tuple((l, e) for l, e in ((3, i), (ell, j)) if e)

@cache
def local(D, l, n):
    if n == 1:
        return tuple(x for x in range(1, l) if pow(x, 5, l) == D % l)
    m = l**n
    return tuple((x - (x**5-D)*pow(5*x**4, -1, m)) % m
                 for x in local(D, l, (n+1)//2))

def roots(D, factors):
    l, e = factors[0]
    A = local(D, l, 5*e)
    if len(factors) == 1:
        return A
    t, f = factors[1]
    m, n = l**(5*e), t**(5*f)
    inv = pow(m, -1, n)
    return tuple(a + m*(((b-a)*inv) % n)
                 for a in A for b in local(D, t, 5*f))

# For an irrational x, p/q is a convergent exactly between its two
# parent mediants. The sign of d determines which endpoint matters.
def is_convergent(p, q, k, d):
    if 2*abs(d)*q <= p**4:
        return True
    b = pow(p, -1, q)
    a = (p*b-1)//q
    if d > 0:
        return (p+a)**5 < k*(q+b)**5
    return k*(2*q-b)**5 < (2*p-a)**5

fifths = {m: {pow(x, 5, m) for x in range(m)} for m in (11, 31, 41)}
def perfect_fifth(k):
    return (all(k % m in rs for m, rs in fifths.items())
            and integer_nthroot(k, 5)[1])

best, stats, eligible, box_eligible = {}, Counter(), Counter(), Counter()
control = None
def record(key, n, z, obj):
    old = best.get(key)
    if old is None or n*old[1] > old[0]*z:
        best[key] = (n, z, obj)

for q in sorted(qs):
    Q = q**5
    for A in Ds:
        if gcd(A, q) != 1:
            continue
        stats["unsigned (D,q)"] += 1
        rs = roots(A, qs[q])
        assert len(set(rs)) == len(rs)
        for root in rs:
            assert pow(root, 5, Q) == A % Q
            for D, r in ((A, root), (-A, Q-root)):
                stats["signed roots"] += 1
                x, y = r, Q
                u0, u1 = 1, 0
                sign = 1
                while y:
                    a, rem = divmod(x, y)
                    u = a*u1 + u0
                    x, y, u0, u1 = y, rem, u1, u
                    signed_p = sign*rem  # exactly r*u - h*Q
                    sign = -sign
                    if signed_p <= 0:
                        continue
                    p = signed_p
                    stats["positive residuals"] += 1
                    if gcd(p, q) != 1 or gcd(p, u) != 1:
                        continue
                    d = D*u**5
                    S = p**5
                    T = S-d
                    if T < 2*Q:
                        continue
                    k, err = divmod(T, Q)
                    assert err == 0
                    if gcd(p, k) != 1 or not is_convergent(p, q, k, d) or perfect_fifth(k):
                        continue
                    var = u > 1
                    eligible[D, var] += 1
                    P = abs(d)*p*k*q
                    n, z = min(S, T)**2, P**3
                    obj = (D, u, p, q, k, d)
                    record(("all", var), n, z, obj)
                    if var:
                        record(("D", D), n, z, obj)
                    if u < q and p < q*q:
                        box_eligible[D, var] += 1
                        record(("box", var), n, z, obj)
                    if (D, u, p, q, k) == (2, 1, 23, 9, 109):
                        control = Fraction(n, z)
                    if n > z:
                        L, C, H = (2*p*q-1)**5, k*(2*q*q)**5, (2*p*q+1)**5
                        assert L < C < H and not integer_nthroot(k, 5)[1]
                        print("WIN (s,k,p,q,d), D,u, gcd(p,q),gcd(p,k), floor_root(k), M²-P³, L,C,H:",
                              (5,k,p,q,d), D,u, gcd(p,q),gcd(p,k),
                              integer_nthroot(k,5)[0], n-z, L,C,H)

assert control == Fraction(4782969, 10609624)
print("distinct q:", len(qs), "counts:", dict(stats), "Reyssat R:", control)
for key in (("all", False), ("all", True), ("box", False), ("box", True)):
    row = best.get(key)
    print(key, "best (R, (D,u,p,q,k,d)):",
          (str(Fraction(row[0], row[1])), row[2]) if row else None)
for D in sorted((*Ds, *(-a for a in Ds))):
    row = best.get(("D", D))
    print("D:", D, "eligible u=1, u>1, boxed u>1:",
          eligible[D,False], eligible[D,True], box_eligible[D,True],
          "best u>1:", (str(Fraction(row[0], row[1])), row[2]) if row else None)
```
