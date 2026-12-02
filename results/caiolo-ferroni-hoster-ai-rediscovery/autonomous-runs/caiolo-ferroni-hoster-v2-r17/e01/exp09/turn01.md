```python
from math import comb
from itertools import accumulate
import sympy as S

m, t = S.symbols("m t")

def dowling(R, M):
    W, T = [1], [[1]]
    for r in range(1, R + 1):
        a = 1 + (r - 1)*M
        W = [v + a*w for v, w in zip([0] + W, W + [0])]
        diff = [0]*(r + 1)
        for k in range(r - 1):
            d = r - k
            for j, c in enumerate(T[k]):
                z = W[k]*c
                diff[j + 1] += z
                diff[j + d] -= z
        T.append(list(accumulate(diff[:-1])))
        h = T[r].copy()
        for k in range(r):
            for j, c in enumerate(T[k]):
                h[j] += W[k]*c
        assert h == h[::-1] and h[0] == W[0]
        g = []
        for j in range((r - 1)//2 + 1):
            g.append(h[j] - sum(c*comb(r - 1 - 2*i, j - i)
                                for i, c in enumerate(g)))
        yield r, h, g

for r, h, g in dowling(7, S.Poly(m, m)):
    if r < 5:
        continue
    g = [S.Poly(c, m) for c in g]
    content = S.gcd_list([c.as_expr() for c in g])
    coeff = [S.cancel(c.as_expr()/content) for c in g]
    G = sum(c*t**j for j, c in enumerate(coeff))
    D = S.Poly(S.discriminant(G, t)*content**(2*len(g)-4), m)
    roots = D.intervals(eps=S.Rational(1, 100000))
    cuts = [(a, b) for (a, b), mult in roots]
    tests = ([cuts[0][0]-1] +
             [(cuts[i][1]+cuts[i+1][0])/2 for i in range(len(cuts)-1)] +
             [cuts[-1][1]+1]) if cuts else [0]
    print("rank", r, "Gamma content", S.factor(content),
          "primitive coefficients ascending", [S.factor(c) for c in coeff])
    print("full discriminant", S.factor(D.as_expr()))
    print("ordered discriminant root isolators with multiplicities", roots)
    print("negative components (numbered 0 to number of roots, left to right)",
          [i for i, q in enumerate(tests) if D.eval(q) < 0], flush=True)

def variations(signs):
    s = [a for a in signs if a]
    return sum(a != b for a, b in zip(s, s[1:]))

def sturm(P):
    A = P.primitive()[1]
    B = A.diff().primitive()[1]
    chain = [A]
    while not B.is_zero:
        chain.append(B)
        # A positive leading coefficient makes prem a positive multiple of rem.
        C = -A.prem(B if B.LC() > 0 else -B)
        A, B = B, C.primitive()[1]
    minus = [int(S.sign(p.LC()))*(-1)**p.degree() for p in chain]
    zero = [int(S.sign(p.TC())) for p in chain]
    return chain[-1].degree(), variations(minus), variations(zero)

orders = [1, 3, 4, 5, 6, 8, 12, 16, 32, 64, 256, 1000, 10**6]
for M in orders:
    checked = 0
    for r, h, g in dowling(32, M):
        if (r, M) == (5, 3):
            assert g == [280*13, 280*76, 280*22]
        if r < 8:
            continue
        P = S.Poly.from_list(g[::-1], gens=t, domain=S.ZZ)
        assert P.TC() > 0 and all(c >= 0 for c in g)
        gcddeg, vminus, vzero = sturm(P)
        Q = P
        if gcddeg:
            Q = P.sqf_part()
            _, vminus, vzero = sturm(Q)
        if vminus - vzero != Q.degree():
            print("COUNTEREXAMPLE r,m", r, M, "H ascending", h, "Gamma ascending", g,
                  "square-free Gamma", Q.as_expr(), "Sturm V(-inf),V(0)",
                  vminus, vzero, flush=True)
            raise SystemExit
        if (r, M) in [(8, 1), (32, 1), (32, 3), (32, 10**6)]:
            print("certificate (r,m,deg,gcddeg,Vminus,Vzero)",
                  (r, M, P.degree(), gcddeg, vminus, vzero),
                  "Gamma ascending" if r == 8 else "", g if r == 8 else "", flush=True)
        checked += 1
    print("m", M, "certified ranks 8..32:", checked, flush=True)
```
