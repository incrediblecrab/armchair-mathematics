```python
from itertools import accumulate
from math import comb, factorial, gcd
from time import monotonic

def primitive(p):
    c = gcd(*p)
    return [a // c for a in p] if c > 1 else p

def neg_rem(a, b):
    # Each elimination scales the rational remainder by a positive integer.
    a = a[:]
    while len(a) >= len(b):
        u, v = a[-1], b[-1]
        g = gcd(u, v)
        scale, mult = abs(v) // g, (u // g) * (1 if v > 0 else -1)
        shift = len(a) - len(b)
        a = [scale*z for z in a]
        for j, z in enumerate(b):
            a[j + shift] -= mult*z
        while a and not a[-1]:
            a.pop()
    return primitive([-z for z in a])

def variations(signs):
    signs = [z > 0 for z in signs if z]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm(g):
    a = primitive(g)
    b = primitive([j*a[j] for j in range(1, len(a))])
    chain = [a]
    while b:
        chain.append(b)
        a, b = b, neg_rem(a, b)
    if len(a) > 1:
        from sympy import Poly, symbols, ZZ
        t = symbols("t")
        p = Poly.from_list(g[::-1], t, domain=ZZ)
        return sturm([int(z) for z in reversed(p.sqf_part().all_coeffs())])
    minus_inf = [(-1)**(len(p)-1) * p[-1] for p in chain]
    zero = [p[0] for p in chain]
    return len(g)-1, variations(minus_inf), variations(zero)

start = monotonic()
P = [None, [1]]
S = [0, 1]
rows = []
for n in range(2, 81):
    S = [0] + [S[k-1] + (k*S[k] if k < n else 0) for k in range(1, n+1)]
    # Props. 4.6–4.7: (F*)^{-1} H* = (zeta^rev)^sgn.
    # Work with (1-x)P_n, so (1-x)(1+...+x^d) = 1-x^(d+1).
    diff = [0]*(n+1)
    diff[n-1] = (-1)**(n-1)
    diff[n] = -diff[n-1]
    for k in range(1, n):
        d = n-k
        c = -((-1)**d)*S[k]
        for i, z in enumerate(P[k]):
            v = c*z
            diff[i] += v
            diff[i+d+1] -= v
    p = list(accumulate(diff))
    assert p[-2:] == [0, 0]
    p = p[:-2]
    P.append(p)
    assert p == p[::-1] and p[0] == factorial(n-1)

    D = n-2
    g = []
    for j in range(D//2+1):
        g.append(p[j] - sum(a*comb(D-2*i, j-i) for i, a in enumerate(g)))
    if n == 8:
        assert g == [5040, 147518, 416724, 85680]
    if n < 9:
        continue
    while g and not g[-1]:
        g.pop()
    sfdeg, vm, vz = sturm(g)
    rows.append((n, len(g)-1, sfdeg, vm, vz))
    if n in (9, 10) or (n % 10 == 0):
        print("n,deg,sqfdeg,V(-inf),V(0):", rows[-1],
              "elapsed_s", round(monotonic()-start, 2), flush=True)
    if n in (9, 10) or vm-vz != sfdeg:
        print("G ascending:", g, flush=True)
    if vm-vz != sfdeg or monotonic()-start > 150:
        break

print("tested inclusive:", rows[0][0], rows[-1][0])
print("exceptions to (deg,sqfdeg,Vminus,Vzero)=(m,m,m,0), m=floor((n-2)/2):",
      [r for r in rows if r[1:] != ((r[0]-2)//2,)*3 + (0,)])
```
