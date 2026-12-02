```python
from fractions import Fraction
from itertools import combinations
from math import factorial, prod
from operator import mul, sub

def sweep(r):
    K = 3*r
    B = tuple(range(r))
    W = (r, r+1, r+2)
    one = [1] + [0]*K

    def times(f, g):
        return [sum(map(mul, f[:k+1], g[k::-1])) for k in range(K+1)]

    def divide(f, g):
        assert g[0] != 0
        out = []
        for k, x in enumerate(f):
            v, rem = divmod(x - sum(map(mul, g[1:k+1], reversed(out))), g[0])
            assert rem == 0, (r, k, rem)
            out.append(v)
        return out

    moments = []
    for n in range(2*r+2):
        f = one.copy()
        for h in range(1, n+1):
            for k in range(h, 0, -1):
                f[k] = h*f[k] + (n+1-h)*f[k-1]
            f[0] *= h
        assert f[0] == factorial(n)
        moments.append(f)

    def triangular(cols):
        T = [[moments[i+j] for j in cols] for i in B]
        prev = one
        for l in range(r-1):
            pivot = T[l][l]
            for i in range(l+1, r):
                for j in range(l+1, len(cols)):
                    z = list(map(sub, times(pivot, T[i][j]),
                                      times(T[i][l], T[l][j])))
                    T[i][j] = divide(z, prev) if l else z
            prev = pivot
        return T

    def constant(cols):
        return prod(factorial(j) for j in cols)*prod(y-x for x,y in combinations(cols, 2))

    T = triangular(B+W)
    base = T[-1][r-1]
    assert base[0] == constant(B)
    H = {}
    for w in W:
        # Back-substitute for det(M) times the solution, hence integral at every degree.
        y = {}
        for i in reversed(B):
            z = times(base, T[i][w])
            for j in range(i+1, r):
                z = list(map(sub, z, times(T[i][j], y[j])))
            y[i] = divide(z, T[i][i])
            sign = (-1)**(r-1-i)
            H[i,w] = [sign*x for x in y[i]]
            assert H[i,w][0] == constant(tuple(x for x in B if x != i)+(w,))

    margins = []
    relative = []
    pos = zero = neg = 0
    above = equal = below = 0
    for p in (1, r//4):
        for q in (p+2, p+3):
            u = r
            for v in (r+1, r+2):
                J = tuple(x for x in B if x not in (p,q))+(u,v)
                A = times(H[p,v], H[q,u])
                E = times(H[p,u], H[q,v])
                N = list(map(sub, A, E))
                d = divide(N, base)
                e0 = Fraction((q-p)*(v-u), (u-p)*(v-q))
                assert Fraction(N[0], A[0]) == e0 and d[0] == constant(J)
                if (p,q,v) == (1,3,r+1):
                    assert triangular(J)[-1][-1] == d
                    print("sample", (r,p,q,u,v), "e0", str(e0),
                          "floor(1e9*margin) at k=r,2r,3r",
                          [10**9*N[k]//A[k] for k in (r,2*r,K)],
                          flush=True)
                    if r == 8:
                        print("sample exact d_24 =", d[24], flush=True)
                for k, x in enumerate(d):
                    pos += x > 0
                    zero += x == 0
                    neg += x < 0
                    if x < 0:
                        print("NEGATIVE", "I", B, "J", J, "k", k, "S", sum(B)+sum(J),
                              "coefficient", x, flush=True)
                for k in range(r, K+1):
                    assert A[k] > 0
                    e = Fraction(N[k], A[k])
                    margins.append((e,p,q,v,k))
                    relative.append((e/e0,p,q,v,k))
                    above += e > e0
                    equal += e == e0
                    below += e < e0

    def bounds(records):
        return [(10**9*x.numerator//x.denominator, p,q,v,k)
                for x,p,q,v,k in (min(records), max(records))]
    print("rank", r, "quotient coefficients (+,0,-)", (pos,zero,neg),
          "interior margins vs edge (>,=,<)", (above,equal,below),
          "extrema (floor(1e9*margin),p,q,v,k)", bounds(margins),
          "relative extrema (floor(1e9*margin/e0),p,q,v,k)", bounds(relative),
          flush=True)

for r in (8,12,16,20):
    sweep(r)
```
