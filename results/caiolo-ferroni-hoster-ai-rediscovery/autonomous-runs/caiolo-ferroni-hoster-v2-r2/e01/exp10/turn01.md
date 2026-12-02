```python
from math import comb, gcd
from time import monotonic
from sympy import Poly, symbols

z = symbols("z")

def projective_gammas(q, R):
    H, K, row = [[1]], [None, [1]], [1]
    for n in range(1, R + 1):
        row = [1] + [row[d-1] + q**d * row[d] for d in range(1, n)] + [1]
        if n > 1:
            a = K[-1]
            b = [0] * n
            for j, u in enumerate(a):
                b[j] -= u
                b[j+1] += q**(n-1) * u
            K.append(b)
        h = [0] * n
        for d in range(1, n + 1):
            for i, u in enumerate(K[d]):
                c = row[d] * u
                for j, v in enumerate(H[n-d]):
                    h[i+j] += c*v
        assert h == h[::-1] and h[0] == q**comb(n, 2)
        H.append(h)
        rem, g = h[:], []
        for j in range((n-1)//2 + 1):
            c = rem[j]
            g.append(c)
            for i in range(n-2*j):
                rem[i+j] -= c * comb(n-1-2*j, i)
        assert not any(rem) and g[-1] > 0
        yield n, g

def primitive(a):
    while a and not a[-1]:
        a.pop()
    if not a:
        return []
    c = gcd(*a)
    return [v//c for v in a]

def sturm(a):
    seq = [primitive(a[:])]
    b = primitive([i*a[i] for i in range(1, len(a))])
    while b:
        r = seq[-1][:]
        seq.append(b)
        B = b if b[-1] > 0 else [-v for v in b]
        while r and len(r) >= len(B):
            shift, lc = len(r)-len(B), r[-1]
            r = [B[-1]*v for v in r]
            for i, v in enumerate(B):
                r[shift+i] -= lc*v
            r = primitive(r)
        b = [-v for v in r]
    return seq

def variations(values):
    s = [v > 0 for v in values if v]
    return sum(a != b for a, b in zip(s, s[1:]))

def certificate(g):
    s = sturm(g)
    gcddeg = len(s[-1])-1
    if gcddeg:
        P = lambda a: Poly.from_list(a[::-1], z, domain="ZZ")
        sf = P(g).exquo(P(s[-1]))
        s = sturm([int(c) for c in sf.all_coeffs()[::-1]])
    return (len(s[0])-1, gcddeg,
            variations(p[-1] * (-1)**(len(p)-1) for p in s),
            variations(p[0] for p in s))

for q, R in [(2, 36), (3, 32), (4, 30), (5, 28), (7, 26), (8, 26), (9, 26)]:
    start = monotonic()
    repeated = []
    for r, g in projective_gammas(q, R):
        deg, gcddeg, vminus, vzero = certificate(g)
        if q == 2 and r in (5, 7):
            print("sample (r,q), gamma ascending, V:", (r,q), g, (vminus,vzero))
        if gcddeg:
            repeated.append((r,gcddeg))
        if vminus-vzero != deg:
            print("FAIL (r,q), gamma ascending, squarefree degree, gcd degree, V(-inf), V(0):",
                  (r,q), g, deg, gcddeg, vminus, vzero, flush=True)
            raise SystemExit
    print("PASS q, all ranks 1..R, last V, repeated, seconds:",
          q, R, (vminus,vzero), repeated, round(monotonic()-start, 2), flush=True)
```
