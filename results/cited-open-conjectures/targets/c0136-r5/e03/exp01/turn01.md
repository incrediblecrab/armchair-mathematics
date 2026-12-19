```python
from itertools import permutations
from math import factorial, prod, lcm
from sympy import QQ, primerange
from sympy.polys.rings import ring

def vp(m, p):
    assert m > 0
    e = 0
    while m % p == 0:
        m //= p
        e += 1
    return e

def check(n, H):
    R, *v = ring(",".join([f"a{i}" for i in range(n)] +
                          [f"x{i}" for i in range(n)]), QQ)
    a, x = v[:n], v[n:]
    X = sum(x)
    det = {(i,j): a[i]*x[j] - a[j]*x[i]
           for i in range(n) for j in range(i+1,n)}
    common = prod(det.values(), start=R.one)
    assert all(int(c) in (-1, 1) for c in det[0,1].values())
    primes = list(primerange(5, 2*H+4))
    assert all(any(int(c) % p for c in common.values()) for p in primes)
    cleared = [R.zero for _ in range(H+1)]
    for tail in permutations(range(1,n)):
        order = (0,) + tail
        edges = list(zip(order, order[1:]))
        used = {tuple(sorted(e)) for e in edges}
        sign = (-1)**sum(i > j for i,j in edges)
        pref = sign * prod((x[i] for i in order[1:-1]), start=R.one)
        pref *= prod((d for e,d in det.items() if e not in used), start=R.one)
        coeff = [R.one] + [R.zero for _ in range(H)]
        A, Y = a[0], x[0]
        for j in tail:
            z = A*x[j] - a[j]*Y
            zeta = [z**(2*k+1) * QQ(1, 4**k * factorial(2*k+1))
                    for k in range(H+1)]
            coeff = [sum((coeff[h-k]*zeta[k] for k in range(h+1)), R.zero)
                     for h in range(H+1)]
            A, Y = A+a[j], Y+x[j]
        for h in range(H+1):
            cleared[h] += pref*coeff[h]

    moments = []
    for h, numerator in enumerate(cleared):
        P = numerator.exquo(common)
        image = {}
        for mon, c in P.items():
            assert sum(mon[:n]) == 2*h and sum(mon[n:]) == 2*h+n-2
            assert all(vp(int(c.denominator), p) <= 2*h//(p-1) for p in primes)
            if any(d % 2 for d in mon[:n]):
                continue
            out = (0,)*n + tuple(mon[n+i]+mon[i]//2 for i in range(n))
            mult = (-1)**h * prod(prod(range(1,d,2)) for d in mon[:n])
            image[out] = image.get(out, QQ.zero) + mult*c
        moments.append(R.from_dict(image))

    for g in range(1,H+1):
        numerator = sum((moments[g-ell] * X**(3*ell) *
                         QQ(1, 24**ell * factorial(ell))
                         for ell in range(g+1)), R.zero)
        F = numerator.exquo(X)
        assert all(sum(mon) == 3*g+n-3 for mon in F)
        assert all(vp(int(c.denominator), p) <= 2*g//(p-1)
                   for c in F.values() for p in primes)
        if g == H or (n,g) in ((2,2),(3,2)):
            eligible = {mon[n:]: c for mon,c in F.items() if min(mon[n:]) >= 2}
            den = lcm(*(int(c.denominator) for c in eligible.values()))
            print("n,g =", (n,g), "eligible labeled profiles =", len(eligible),
                  "LCM exponents =", {p:vp(den,p) for p in primes if den % p == 0},
                  flush=True)
            if (n,g) in ((2,2),(3,2)):
                print("exact coefficients:", {k:str(c) for k,c in eligible.items()})
    print("Both polynomial divisions and all bidegree/content checks passed:",
          "n =", n, "through genus", H, flush=True)

for n,H in ((2,21),(3,5),(4,2)):
    check(n,H)
```
