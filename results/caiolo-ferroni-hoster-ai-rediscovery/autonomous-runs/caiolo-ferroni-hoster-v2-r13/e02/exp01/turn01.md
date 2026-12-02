```python
from math import comb
from functools import cache
import sympy as sp

def experiment(q):
    m = q**4

    @cache
    def gauss(d, k):
        if not 0 <= k <= d:
            return 0
        if k == 0 or k == d:
            return 1
        return gauss(d-1, k-1) + q**k * gauss(d-1, k)

    # Type (rank, projective vector dimension, number of marks).
    types = [(r, r-s, s) for r in range(5) for s in range(r+1)]
    graph = (4, 4, 1)
    top = (5, 8, m)
    types += [graph, top]
    n = len(types)
    ng = m*q**12
    hyp = {(4, 4-s, s): comb(m, s)*gauss(8, 4-s) for s in range(5)}
    hyp[4, 4, 0] -= ng
    hyp[4, 3, 1] -= ng*gauss(4, 3)
    hyp[graph] = ng
    assert min(hyp.values()) >= 0

    # Z[i,j] counts flats of type i below one fixed flat of type j.
    # Matrix products aggregate incidence convolutions by the intermediate type.
    Z = [[int(i == j) for j in range(n)] for i in range(n)]
    for j, (R, D, S) in enumerate(types):
        for i, (r, d, s) in enumerate(types[:j]):
            if r < R:
                Z[i][j] = hyp[types[i]] if r == 4 else gauss(D, d)*comb(S, s)

    mu = [[int(i == j) for j in range(n)] for i in range(n)]
    for j in range(n):
        for i in range(j):
            mu[i][j] = -sum(mu[i][k]*Z[k][j] for k in range(i, j))

    ranks = [t[0] for t in types]
    def H(x):
        h = [1] + [0]*(n-1)
        for j in range(1, n):
            for i in range(j):
                if not Z[i][j]:
                    continue
                # chi = mu*zeta^rev, so chi^rev = mu^rev*zeta.
                K = (-1)**(ranks[j]-ranks[i])*sum(
                    mu[i][k]*x**(ranks[k]-ranks[i])*Z[k][j]
                    for k in range(i, j+1))
                reduced, rem = divmod(K, x-1)
                assert rem == 0
                h[j] += h[i]*reduced  # H*(-bar K) = I
        return h[-1]

    # Five distinct evaluations determine the polynomial, whose degree is at most 4.
    a, c, hm2 = H(0), H(-1), H(-2)
    b, rem = divmod(a + 4*c - hm2, 2)
    assert rem == 0
    def quartic(x):
        return a*(1+x)**4 + b*x*(1+x)**2 + c*x*x
    assert all(H(x) == quartic(x) for x in (2, 3))

    # Check the proposed flag-triple calculation independently.
    def J(d, s):
        P, L, D = (gauss(d, k) for k in (1, 2, 3))
        T = P*comb(s, 2) + comb(s, 3)
        return (q**3*D + q*s*L + T - q*L - s*P - comb(s, 2) + P+s-1,
                2*(q*q+q)*D + (q-1)*L + 2*(q+1)*s*L + 4*T - 2*(P+s)+3,
                L + s*P + comb(s, 2)-1)
    flags = tuple(sum(count*J(d, s)[k] for (_, d, s), count in hyp.items())
                  - J(8, m)[k] for k in range(3))
    assert flags == (a, b, c), (q, flags, (a, b, c))
    return a, b, c

x = sp.symbols("x")
first_negative = True
for q in (2, 4, 8, 16, 32, 64, 256, 2**20):
    a, b, c = experiment(q)
    delta = b*b - 4*a*c
    print("q =", q, "sign(delta) =", (delta > 0) - (delta < 0),
          "floor(100*delta/q^43) =", (100*delta)//q**43)
    if (delta < 0 and first_negative) or q == 2**20:
        first_negative = False
        p = sp.Poly(a*(1+x)**4 + b*x*(1+x)**2 + c*x*x, x)
        print("gamma =", (a, b, c))
        print("delta =", delta)
        print("squarefree degree =", p.sqf_part().degree(),
              "real roots =", p.count_roots(-sp.oo, sp.oo))
        print("floors of a/q^22, b/q^21, c/q^21 =",
              (a//q**22, b//q**21, c//q**21))
```
