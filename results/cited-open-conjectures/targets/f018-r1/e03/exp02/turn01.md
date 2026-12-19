```python
from math import comb, factorial, gcd
from functools import cache
from fractions import Fraction
import sympy as sp

def test(k):
    N = k*k
    C = [[comb(i, j) for j in range(i+1)] for i in range(2*k+2)]

    # G[s] = (N+2k)!/(N+s)!, with reciprocal negative factorials zero.
    G = {2*k: 1}
    for s in range(2*k, -2*k, -1):
        G[s-1] = G[s] * (N+s)
    D = G[0]**3
    fall = []
    for j in range(2*k+1):
        row = [1]
        for x in range(k):
            row.append(row[-1] * (2*N+j-x))
        fall.append(row)

    @cache
    def T(x, y):
        # Balanced coefficient of (a+b+c)^(3N) ((a+c)/b)^x ((b+c)/a)^y,
        # multiplied by D / multinom(3N;N,N,N).
        return G[y] * sum(C[y][j] * G[x-j] * G[j-y] * fall[j][x]
                          for j in range(y+1))

    left = [T(x, k+x) for x in range(k+1)]
    vals, bulk = [], []
    for h in (k-1, k, k+1):
        val = lim = 0
        for t in range(min(k, h)+1):
            # x = number of f-choices in Q35; t = number of c-choices in Q17.
            # s = number of f-choices in Q17. After the f-choices, k+s
            # sites outside Q17 remain available for the other h-t c-choices.
            b = h-t
            S = [C[k-t][s] * (C[k+s][b] if b <= k+s else 0)
                 for s in range(k-t+1)]
            U = V = 0
            for x in range(k+1):
                W = C[k][x] * sum(S[s] * C[k][k-x-s]
                                  for s in range(min(k-t, k-x)+1))
                U += W * left[x]
                V += W << (k+2*x)
            val += C[k][t] * U * T(k-t, h-t)
            lim += (C[k][t] * V) << (k+h-2*t)
        vals.append(val)
        bulk.append(lim)

    if k <= 3:
        A = factorial(3*N)//factorial(N)**3
        actual = []
        for v in vals:
            q, r = divmod(v*A*A, D*D)
            assert not r
            actual.append(q)
        print("k", k, "exact Laurent triple", actual, flush=True)
        if k == 1:
            a,b,c,d,e,f = sp.symbols("a b c d e f")
            qs = (f*(a+c)/b + 1 + c*(e+f)/d,
                  f*(d+f)/e + (b+c)*(d+f)/(a*e) + c*(b+c)/a,
                  f + (b+c)/a + c*(b+c)*(e+f)/(a*d))
            shift = (2,1,0,2,1,0)
            P = sp.Poly(sp.cancel(a**2*b*d**2*e*sp.prod(qs)), a,b,c,d,e,f)
            def tri(v):
                return (factorial(3)//(factorial(v[0])*factorial(v[1])*factorial(v[2]))
                        if min(v) >= 0 and sum(v) == 3 else 0)
            direct = []
            for h in (0,1,2):
                target = (1,1,1+h,1,1,2)
                total = 0
                for m, coeff in P.terms():
                    v = [i+j-l for i,j,l in zip(target,shift,m)]
                    total += int(coeff)*tri(v[:3])*tri(v[3:])
                direct.append(total)
            assert direct == actual
    L,M,R = vals
    assert min(vals) > 0
    ratio = Fraction(M*M, L*R)
    bulk_ratio = Fraction(bulk[1]**2, bulk[0]*bulk[2])
    if ratio < 1:
        g = gcd(gcd(L,M),R)
        print("FAIL k,N =", k,N, "primitive triple =", (L//g,M//g,R//g),
              "Laurent center =", (-2*N,-2*N,N-2*k,-2*N,-2*N,N-2*k), flush=True)
    return ratio, bulk_ratio

ks = list(range(1,33)) + [40,48,64,80,96,128]
best = previous = None
decreasing = True
print("k | floor(10^8 M^2/LR) | floor(10^8 k*(M^2/LR-1)) | same scaled excess in bulk")
for k in ks:
    r, rb = test(k)
    print(k, int(10**8*r), (10**8*k*(r-1))//1, (10**8*k*(rb-1))//1, flush=True)
    if best is None or r < best[0]:
        best = (r,k)
    decreasing &= previous is None or r < previous
    previous = r
    if r < 1:
        break
print("smallest ratio at k =", best[1], "strictly decreasing on tested list =", decreasing)
```
