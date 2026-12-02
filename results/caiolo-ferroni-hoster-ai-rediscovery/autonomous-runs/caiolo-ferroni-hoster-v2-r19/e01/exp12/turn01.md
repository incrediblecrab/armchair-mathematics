```python
from math import comb, gcd
from functools import reduce

# Coefficient lists are in ascending order.
def primitive(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    if not p:
        return []
    g = reduce(gcd, p, 0)
    return [v // g for v in p]  # divide only by a positive integer

def negative_remainder(a, b):
    # Replacing the divisor by -b does not change the rational remainder.
    b = b if b[-1] > 0 else [-v for v in b]
    a = a[:]
    while len(a) >= len(b):
        shift = len(a) - len(b)
        g = gcd(a[-1], b[-1])
        u, v = b[-1] // g, a[-1] // g
        a = [u * c for c in a]
        for j, c in enumerate(b):
            a[shift + j] -= v * c
        while a and a[-1] == 0:
            a.pop()
    return primitive([-c for c in a])

def variations(signs):
    s = [v for v in signs if v]
    return sum(a != b for a, b in zip(s, s[1:]))

def sturm(p):
    a = primitive(p)
    b = primitive([i * a[i] for i in range(1, len(a))])
    seq = [a]
    while b:
        seq.append(b)
        a, b = b, negative_remainder(a, b)
    sgn = lambda x: (x > 0) - (x < 0)
    vm = variations([sgn(f[-1]) * (-1)**(len(f)-1) for f in seq])
    vz = variations([sgn(f[0]) for f in seq])
    return vm, vz, len(seq[-1]) - 1

def scan(q, limit):
    H, K, row = [[1]], [None, [1]], [1]
    for r in range(1, limit + 1):
        row = [1] + [row[d-1] + q**d * row[d] for d in range(1, r)] + [1]
        if r > 1:
            k, t = K[-1], q**(r-1)
            K.append([a+b for a, b in zip([-c for c in k]+[0], [0]+[t*c for c in k])])
        h = [0] * r
        for d in range(1, r+1):
            for i, c in enumerate(K[d]):
                w = row[d] * c
                for j, v in enumerate(H[r-d]):
                    h[i+j] += w * v
        assert h == h[::-1] and h[0] == q**comb(r, 2)
        H.append(h)
        n = r-1
        gamma = []
        for j in range(n//2+1):
            gamma.append(h[j] - sum(gamma[i]*comb(n-2*i, j-i) for i in range(j)))
        assert all(c > 0 for c in gamma)
        vm, vz, gcddeg = sturm(gamma)
        if gcddeg or vm-vz != len(gamma)-1:
            import sympy as sp
            z = sp.Symbol("z")
            p = sp.Poly.from_list(gamma[::-1], z)
            factors = p.sqf_list()[1]
            cert = [(f.degree(), m, sturm([int(c) for c in f.all_coeffs()[::-1]])[:2])
                    for f, m in factors]
            realneg = sum(m*(a-b) for _, m, (a,b) in cert)
            print("EXCEPTION", "q,r", q, r, "square-free factors (degree,multiplicity,Vpair)", cert,
                  "negative roots with multiplicity", realneg, "degree", p.degree(), flush=True)
            if realneg != p.degree():
                print("COUNTEREXAMPLE PG(r-1,q)", r-1, q, "H ascending", h,
                      "Gamma ascending", gamma, flush=True)
                return False
        if r == 7 and q == 2:
            print("sample q=2 r=7 Gamma ascending", gamma, "V(-inf),V(0)", vm, vz, flush=True)
        if r % 8 == 0 or r == limit:
            print("q", q, "all ranks through", r, "passed; endpoint Gamma degree, V(-inf), V(0), gcd degree:",
                  len(gamma)-1, vm, vz, gcddeg, flush=True)
    return True

for q, limit in [(2, 48), (3, 32), (4, 28), (5, 24)]:
    if not scan(q, limit):
        break
```
