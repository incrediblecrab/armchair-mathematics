```python
from math import comb, gcd
from time import monotonic
from itertools import accumulate

start = monotonic()
limit = 64
H = {}

def multiply_factor(p, terms):
    out = {}
    for (i, j), c in p.items():
        for di, dj, v in terms:
            key = i + di, j + dj
            out[key] = out.get(key, 0) + c*v
    return out

def chow(T, a, b, rows):
    r = a + 2*b + int(T != "U")
    if not r:
        return (1,)
    diff = [0]*(r+2)
    # D H* = (zeta^rev)^sgn by Propositions 4.6-4.7,
    # with D_st = (-1)^d (1+x+...+x^d).
    for target, positive, subtract in rows:
        for (i, j), m in positive.items():
            m -= subtract.get((i, j), 0)
            if not m or (T == target and (a, b) == (i, j)):
                continue
            d = r - i - 2*j - int(target != "U")
            assert m > 0 and d > 0
            c = m if d % 2 else -m
            for h, v in enumerate(H[target, i, j]):
                cv = c*v
                diff[h] += cv
                diff[h+d+1] -= cv
    coeff = list(accumulate(diff))[:r+1]
    coeff[r] += (-1)**r
    assert coeff.pop() == 0 and coeff == coeff[::-1] and min(coeff) > 0
    return tuple(coeff)

def gamma(p):
    n = len(p)-1
    g = []
    for i in range(n//2+1):
        g.append(p[i] - sum(v*comb(n-2*j, i-j) for j, v in enumerate(g)))
    return g

def primitive(p):
    while p and not p[-1]:
        p.pop()
    if not p:
        return []
    c = gcd(*p)
    return [v//c for v in p] if c != 1 else p

def neg_remainder(a, b):
    # Positive scaling preserves the signs in the ordinary rational Sturm chain.
    if b[-1] < 0:
        b = [-v for v in b]
    a = a[:]
    while len(a) >= len(b):
        shift = len(a)-len(b)
        g = gcd(b[-1], a[-1])
        u, v = b[-1]//g, a[-1]//g
        a = [u*t for t in a]
        for j, t in enumerate(b):
            a[shift+j] -= v*t
        while a and not a[-1]:
            a.pop()
    return primitive([-v for v in a])

def variations(signs):
    signs = [s for s in signs if s]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm(p):
    p = primitive(list(p))
    seq = [p]
    q = primitive([i*p[i] for i in range(1, len(p))])
    while q:
        seq.append(q)
        p, q = q, neg_remainder(p, q)
    sign = lambda v: (v > 0) - (v < 0)
    return (len(seq[-1])-1,
            variations(sign(q[-1])*(-1)**(len(q)-1) for q in seq),
            variations(sign(q[0]) for q in seq),
            variations(sign(q[-1]) for q in seq))

def direct_certificate(p):
    from sympy import Poly, symbols
    x = symbols("x")
    f = Poly.from_list(list(reversed(p)), x, domain="ZZ").sqf_part()
    gd, vm, vz, vp = sturm([int(c) for c in reversed(f.all_coeffs())])
    assert gd == 0
    return f.degree(), vm, vz, vp

def search():
    prev, older = {}, {}
    tested = simple = total_negative = 0
    for n in range(limit+1):
        current = {}
        for b in range(n//2+1):
            a = n-2*b
            for k in (1, 2):
                if n == 0:
                    p = {(0, 0): 1}
                elif a:
                    p = multiply_factor(prev[b, k], [(1, 0, 1), (0, 0, k)])
                else:
                    p = multiply_factor(older[b-1, k],
                                        [(0, 1, 1), (1, 0, 2*k+1), (0, 0, k*k)])
                current[b, k] = p
            p1, p2 = current[b, 1], current[b, 2]
            B = {(a+b-j, j): comb(b, j) for j in range(b+1)}
            H["U", a, b] = chow("U", a, b, [("U", p1, {})])
            H["E", a, b] = chow("E", a, b, [("E", p2, {}), ("U", p1, {})])
            if not n:
                continue
            h = H["N", a, b] = chow("N", a, b,
                                      [("N", B, {}), ("E", p2, B), ("U", p1, B)])
            assert h[0] == 2**a * 6**b - 2**b
            if not (a and b):
                continue
            g = gamma(h)
            while g and not g[-1]:
                g.pop()
            gd, vm, vz, vp = sturm(g)
            # H=(1+x)^n gamma(x/(1+x)^2). Each negative gamma root
            # lifts to two distinct negative reciprocal roots.
            m = len(g)-1
            if gd == 0 and vm-vz == m:
                distinct = 2*m + int(n > 2*m)
            else:
                sd, hm, hz, hp = direct_certificate(h)
                distinct = hm-hz
                if distinct < sd:
                    print("HIT (a,b), H ascending:", (a,b), h)
                    print("H square-free degree, V(-inf), V(0), V(+inf):",
                          (sd, hm, hz, hp), flush=True)
                    return
            tested += 1
            simple += int(distinct == n)
            total_negative += distinct
            if (a, b) in {(1,1), (2,1), (1,2), (3,3), (2,5)}:
                print("sample", (a,b), "H ascending", h,
                      "H square-free degree and variations", direct_certificate(h),
                      flush=True)
        older, prev = prev, current
        if n and (n % 8 == 0 or n == limit or monotonic()-start > 210):
            print("through a+2b =", n, "tested =", tested, "square-free =", simple,
                  "total distinct negative roots =", total_negative, flush=True)
        if monotonic()-start > 210:
            break

search()
```
