```python
from math import comb, factorial, gcd
from time import monotonic

def primitive(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    if not p:
        return []
    g = gcd(*p)
    return [v // g for v in p]

def negrem(a, b):
    # Use a positive leading multiplier, so the pseudo-remainder has
    # the sign of the ordinary rational remainder before negation.
    a = a[:]
    b = b if b[-1] > 0 else [-v for v in b]
    while len(a) >= len(b):
        shift = len(a) - len(b)
        g = gcd(a[-1], b[-1])
        u, v = b[-1] // g, a[-1] // g
        a = [u * z for z in a[:shift]] + [
            u * z - v * w for z, w in zip(a[shift:], b)
        ]
        while a and a[-1] == 0:
            a.pop()
    return primitive([-z for z in a])

def sturm(p):
    a = primitive(p)
    b = primitive([i * a[i] for i in range(1, len(a))])
    chain = [a]
    while b:
        chain.append(b)
        if len(b) == 1:
            break
        a, b = b, negrem(a, b)
    return chain

def certificate(gamma):
    chain = sturm(gamma)
    if len(chain[-1]) > 1:
        from sympy import Poly, symbols, ZZ
        t = symbols("t")
        p = Poly.from_list(gamma[::-1], t, domain=ZZ).sqf_part()
        chain = sturm([int(v) for v in reversed(p.all_coeffs())])
    def sign(v):
        return "+" if v > 0 else "-" if v < 0 else "0"
    left = "".join(sign(p[-1] * (-1)**(len(p)-1)) for p in chain)
    right = "".join(sign(p[0]) for p in chain)
    def variations(s):
        s = s.replace("0", "")
        return sum(a != b for a, b in zip(s, s[1:]))
    return len(chain[0])-1, variations(left)-variations(right), left, right

U = [[], [1]]
c = [0, 1]
start = monotonic()
last = None
for n in range(2, 81):
    c = [0] + [c[k-1] + (n-1)*(c[k] if k < n else 0)
               for k in range(1, n+1)]
    D = n-2
    diff = [0]*(D+2)
    h = [0]*(D+1)
    for k in range(1, n):
        gap = n-k
        for j, v in enumerate(U[k]):
            w = c[k]*v
            h[j] += w
            if gap >= 2:
                diff[j+1] += w
                diff[j+gap] -= w
    acc = 0
    u = []
    for j in range(D+1):
        acc += diff[j]
        u.append(acc)
        h[j] += acc
    U.append(u)
    assert h == h[::-1] and h[0] == factorial(n-1)
    residual = h[:]
    gamma = []
    for j in range(D//2+1):
        a = residual[j]
        gamma.append(a)
        for i in range(D-2*j+1):
            residual[j+i] -= a*comb(D-2*j, i)
    assert not any(residual) and all(v > 0 for v in gamma)
    if n == 8:
        assert gamma == [5040, 147518, 416724, 85680]
    if n < 9:
        continue
    sd, count, left, right = certificate(gamma)
    if count != sd:
        print("FIRST DEFICIT", n, "H ascending", h, "gamma ascending", gamma,
              "sqfree degree", sd, "negative roots", count,
              "signs(-inf)", left, "signs(0)", right, flush=True)
        break
    if n in (9, 10):
        print("N", n, "gamma ascending", gamma, "Sturm", left, right, count, flush=True)
    if sd != len(gamma)-1:
        print("repeated roots at N", n, "square-free degree", sd, flush=True)
    last = (n, sd, count, left, right)
    if n % 10 == 0:
        print("through", n, "seconds", round(monotonic()-start, 2), flush=True)
    if monotonic()-start > 115:
        break
if last:
    print("Contiguous full counts from N=9 through final record:", last)
```
