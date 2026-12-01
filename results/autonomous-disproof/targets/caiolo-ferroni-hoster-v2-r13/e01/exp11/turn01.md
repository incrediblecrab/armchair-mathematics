```python
from math import comb, gcd
from time import monotonic
import sympy as sp

def gamma_rows(q, limit):
    H = [[1]]
    gaussian = [1]
    kernel = [None, [1]]
    for n in range(1, limit + 1):
        gaussian = [1] + [
            gaussian[j-1] + q**j * gaussian[j] for j in range(1, n)
        ] + [1]
        if n > 1:
            a = kernel[-1]
            b = q**(n-1)
            kernel.append([b*u-v for u, v in zip([0]+a, a+[0])])
        h = [0]*n
        for j in range(1, n+1):
            for i, a in enumerate(kernel[j]):
                w = gaussian[j]*a
                for k, b in enumerate(H[n-j]):
                    h[i+k] += w*b
        H.append(h)
        assert h == h[::-1] and h[0] == q**comb(n, 2)
        d = (n-1)//2
        g = []
        residual = h.copy()
        for i in range(d+1):
            c = residual[i]
            g.append(c)
            for k in range(n-2*i):
                residual[i+k] -= c*comb(n-1-2*i, k)
        assert not any(residual) and all(c > 0 for c in g)
        yield n, h, g

def primitive(a):
    while a and not a[-1]:
        a.pop()
    return [v//g for g in [gcd(*a)] for v in a] if a else []

def neg_rem(a, b):
    # Positive scaling at each cancellation preserves Sturm signs.
    r = a.copy()
    while len(r) >= len(b):
        k = len(r)-len(b)
        g = gcd(r[-1], b[-1])
        u = abs(b[-1])//g
        v = (r[-1]//g)*(1 if b[-1] > 0 else -1)
        r = [u*c for c in r]
        for i, c in enumerate(b):
            r[k+i] -= v*c
        r = primitive(r)
    return [-c for c in r]

def variations(a):
    s = [v > 0 for v in a if v]
    return sum(x != y for x, y in zip(s, s[1:]))

def sturm(g):
    a = primitive(list(g))
    seq = [a]
    b = primitive([i*a[i] for i in range(1, len(a))])
    while b:
        seq.append(b)
        a, b = b, neg_rem(a, b)
    return (variations([p[-1]*(-1)**(len(p)-1) for p in seq]),
            variations([p[0] for p in seq]), len(seq[-1])-1)

start = monotonic()
streams = {q: gamma_rows(q, 48) for q in (2, 3)}
passed = {q: [] for q in streams}
for rank in range(1, 49):
    for q, stream in streams.items():
        n, h, g = next(stream)
        d = len(g)-1
        left, right, gcd_degree = sturm(g)
        if gcd_degree or left-right != d:
            t = sp.Symbol("t")
            G = sp.Poly.from_list(g[::-1], t, domain=sp.ZZ)
            S = G.sqf_part()
            sl, sr, sg = sturm(S.all_coeffs()[::-1])
            assert sg == 0
            print("exception: rank, q =", n, q,
                  "primitive Gamma ascending =", primitive(g),
                  "square-free Gamma ascending =", S.all_coeffs()[::-1],
                  "square-free Sturm V(-inf),V(0) =", (sl, sr), flush=True)
            if sl-sr < S.degree():
                print("COUNTEREXAMPLE PG(%d,%d)" % (n-1, q),
                      "H ascending =", h, flush=True)
                raise SystemExit
        passed[q].append((n, d, left, right, gcd_degree))
        if n == 5:
            print("rank 5, q =", q, "H ascending =", h,
                  "Gamma ascending =", g, "Sturm =", (left, right), flush=True)
    if rank % 8 == 0:
        print("through rank", rank, "for both field orders;", round(monotonic()-start, 2),
              "seconds", flush=True)
    if monotonic()-start > 230:
        break
for q, rows in passed.items():
    print("q =", q, "ranks 1..", rows[-1][0],
          "exceptions to (V(-inf),V(0),deg gcd)=(floor((r-1)/2),0,0):",
          [row for row in rows if row[2:] != (row[1], 0, 0)], flush=True)
```
