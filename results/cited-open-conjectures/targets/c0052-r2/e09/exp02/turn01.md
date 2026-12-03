```python
from collections import defaultdict
from functools import cache
from math import comb, factorial, gcd

@cache
def binoms(n):
    return tuple(comb(n, k) for k in range(n + 1))

def singleton(F):
    G = defaultdict(int)
    for (b, c, e), w in F.items():
        if b:
            G[b-1, c+1, e+1] += b*w
        if c:
            G[b+1, c-1, e+1] += c*w
        if e:
            G[b+1, c+1, e-1] += e*w
    return G

def add_piece(out, A, E, S, L, shift, factor):
    # [a^L] factor*y^shift*(y+a)^A*(1+a*y)^E/(1-a^2)^S
    if not factor or L < 0:
        return
    ca, ce = binoms(A), binoms(E)
    den = [comb(S+k-1, k) for k in range(L//2 + 1)]
    for i in range(min(A, L) + 1):
        m = L-i
        v = factor*ca[i]
        for j in range(m % 2, min(E, m) + 1, 2):
            out[shift+A-i+j] += v*ce[j]*den[(m-j)//2]

def boundary_row(F, p, r):
    N = p+r
    out = [0]*(N+2)
    at_one = 0
    for (b, c, e), w in F.items():
        if r < b or (r-b) % 2:
            continue
        n = (r-b)//2
        h, k = b+c, b+e
        if n == 0:
            out[h] += w
            at_one += w
            continue
        # H=B^h C^k. Expand H'*(BC)^n in the Lagrange formula.
        tmp = [0]*len(out)
        A, E, S = h+n, k+n, h+k+2*n
        add_piece(tmp, A-1, E, S, n-1, 0, h)
        add_piece(tmp, A, E-1, S, n-1, 1, k)
        add_piece(tmp, A, E, S+1, n-2, 0, 2*(h+k))
        for j, v in enumerate(tmp):
            q, rem = divmod(v, n)
            assert rem == 0
            out[j] += w*q
        # Independently specialize B=C=1/(1-a) at y=1.
        q, rem = divmod((h+k)*comb(h+k+3*n-1, n-1), n)
        assert rem == 0
        at_one += w*q
    assert not any(out[::2])
    row = out[1::2]  # y P_0(y^2)
    assert sum(row) == at_one and row == row[::-1] and row[0] == 1
    assert len(row)-1 == (N-1)//2
    return row

def neg_remainder(f, g):
    # Descending coefficients. All rescalings before negation are positive.
    h = f
    lc = g[0]
    while len(h) >= len(g):
        a = h[0]
        v = gcd(a, lc)
        m = abs(lc)//v
        q = (a//v)*(1 if lc > 0 else -1)
        h = [m*h[j] - (q*g[j] if j < len(g) else 0)
             for j in range(1, len(h))]
        j = 0
        while j < len(h) and h[j] == 0:
            j += 1
        h = h[j:]
    if h:
        v = gcd(*h)
        h = [-a//v for a in h]
    return h

def variations(values):
    signs = [v > 0 for v in values if v]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm(row):
    f = row[::-1]
    d = len(f)-1
    g = [(d-i)*v for i, v in enumerate(f[:-1])]
    seq = [f]
    while g:
        seq.append(g)
        f, g = g, neg_remainder(f, g)
    return (len(seq[-1])-1,
            variations(k[0]*(-1)**(len(k)-1) for k in seq),
            variations(k[-1] for k in seq),
            variations(k[0] for k in seq))

F = {(1, 0, 0): 1}
totals = [[0]*5 for _ in range(4)]
samples = {}
repeats = []
print("Per p: (r, degree, gcd-degree, V(-inf), V(0), V(+inf))", flush=True)
for p in range(1, 25):
    F = singleton(F)
    assert sum(F.values()) == factorial(p)
    if p < 8:
        continue
    line = []
    for j, r0 in enumerate((p//2, p, 2*p, 4*p)):
        r = r0 + int((p+r0) % 2 == 0)
        row = boundary_row(F, p, r)
        d = len(row)-1
        gd, vm, vz, vp = sturm(row)
        if gd:
            import sympy as sp
            t = sp.Symbol("t")
            sq = sp.Poly.from_list(row[::-1], t, domain=sp.ZZ).sqf_part()
            sf = list(map(int, reversed(sq.all_coeffs())))
            check, vm, vz, vp = sturm(sf)
            assert check == 0 and len(sf)-1 == d-gd
            repeats.append((p, r, gd))
        line.append((r, d, gd, vm, vz, vp))
        for k, val in enumerate((1, d, d-gd, vm-vz, vm-vp)):
            totals[j][k] += val
        if vm-vp < d-gd:
            print("COUNTEREXAMPLE: p,r,i =", (p, r, 0),
                  "ascending row =", row,
                  "squarefree degree =", d-gd,
                  "Sturm variations =", (vm, vz, vp), flush=True)
        if (p, j) == (8, 0):
            samples["first"] = (p, r, row)
        if (p, j) == (24, 3):
            samples["largest"] = (p, r, row[1], sum(row),
                                  sum((-1)**k*v for k, v in enumerate(row)))
    print(p, line, flush=True)
print("By ratio: rows, degree sum, squarefree degree sum, negative roots, real roots")
print(totals)
print("Nonconstant gcd cases:", repeats)
print("First row (ascending):", samples["first"])
print("Largest row (p,r,[t]P,P(1),P(-1)):", samples["largest"])
```
