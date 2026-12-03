```python
from collections import Counter
from itertools import accumulate, combinations
from math import comb, factorial

def fillings(R, L):
    n = R + L
    N = comb(R, 2) + comb(L, 2)
    V = [Counter() for _ in range(3)]
    for j in range(3):
        for marks in combinations(range(n), j):
            bot = [a for a in marks if a < R]
            top = [a - R for a in marks if a >= R]
            B = sum(1 << a for a in bot)
            T = sum(1 << a for a in top)
            # Bottom inversion triples have basement infinity. For binary
            # top triples (a,b,c), Q=1 exactly when a=b and a!=c.
            inv = sum(R-1-a - (B >> (a+1)).bit_count() for a in bot)
            equal_low = ((1 << L)-1) & ~(T | B)
            inv += sum((equal_low & ((1 << a)-1)).bit_count() for a in top)
            inv += sum(L-1-a - (T >> (a+1)).bit_count()
                       for a in top if B & (1 << a))
            maj = (T & ~B).bit_count()
            V[j][N-inv, maj] += 1
        assert sum(V[j].values()) == comb(n, j)
    return V

def numerator(R, L):
    n = R + L
    V0, V1, V2 = fillings(R, L)
    # D = G_B / F, with F=[2][n-4]!, a positive polynomial.
    D = V2.copy()
    for (i, j), v in V1.items():
        for h in range(n-2):
            D[i, j+h] -= v
    even, other = (n, n-3) if n % 2 == 0 else (n-3, n)
    for (i, j), v in V0.items():
        for h in range(0, even, 2):
            for a in range(other):
                D[i, j+1+h+a] += v
    return {ij: v for ij, v in D.items() if v}

def check_slopes(R, L, D):
    N = comb(R, 2) + comb(L, 2)
    pairs = [(u, v) for m in (R, L)
             for u, v in combinations(range(1, m), 2) if v-u >= 2]
    pairs += [(u, v) for u in range(1, R) for v in range(1, L)]
    expected = Counter()
    for u, v in pairs:
        for i, a in ((N-u-v, 1), (N-u, -1), (N-v, -1), (N, 1)):
            expected[i] += a
    actual = Counter()
    for (i, j), a in D.items():
        actual[i] += a
    assert actual == expected
    return max(u+v for u, v in pairs)

def qfactor(n):
    f = [1, 1]
    for m in range(2, n-3):
        p = [0] + list(accumulate(f))
        f = [p[min(a+1, len(f))] - p[max(0, a+1-m)]
             for a in range(len(f)+m-1)]
    return f

def run():
    for c in (1, 2, 3):
        cases = specs = positive = holes = 0
        edge_types = set()
        for R in range(7, 33):
            L, n = R-c, 2*R-c
            N = comb(R, 2) + comb(L, 2)
            D = numerator(R, L)
            U = check_slopes(R, L, D)
            E = N-U
            b = max(j for i, j in D)
            assert min(i for i, j in D) == E
            rows = [(i-E, j, a) for (i, j), a in D.items()]
            edge = tuple(sorted((j, a) for i, j, a in rows if i == 0))
            next_edge = tuple(sorted((j, a) for i, j, a in rows if i == 1))
            edge_types.add((edge, next_edge))
            # The supplied cutoff proof applies to D itself: its t=1
            # boundary-pair slopes were verified above, with M divided out.
            for k in range(1, b+2):
                g = [0] * (k*U+b+1)
                for i, j, a in rows:
                    g[k*i+j] += a
                s = list(accumulate(accumulate(g)))
                assert s[-2:] == [0, 0] and s[-3] == 1
                s = s[:-2]
                if min(s) < 0:
                    f = qfactor(n)
                    full = [0] * (len(f)+len(s)-1)
                    for h, v in enumerate(f):
                        for d, w in enumerate(s):
                            full[h+d] += v*w
                    print("Negative reduced coefficient:", R, c, k,
                          k*E+s.index(min(s)), min(s))
                    print("Full minimum:", min(full), "at", k*E+full.index(min(full)))
                    return
                positive += len(s)-s.count(0)
                holes += s.count(0)
                specs += 1
            cases += 1
            if R in (7, 16, 32):
                f = qfactor(n)
                M = 2*factorial(n-4)
                assert sum(f) == M
                # Full G_B and full S, evaluated at the first interior knot.
                G = Counter()
                for i, j, a in rows:
                    if i <= 1:
                        for h, v in enumerate(f):
                            G[i, j+h] += a*v
                k0 = b+len(f)
                def knot(k):
                    return sum(v*max(0, (1-i)*k-j+1) for (i, j), v in G.items())
                slope = knot(k0+1)-knot(k0)
                assert slope % M == 0
                print("R,c,E,K_D,K_G,slope/M,knot intercept:",
                      R, c, E, b+1, k0, slope//M, knot(k0)-slope*k0)
        print("c,R range,shapes,specializations,positive reduced coefficients,"
              "interior zeros:", c, (7, 32), cases, specs, positive, holes)
        print("first two q-slices of D (t-degree, coefficient):", sorted(edge_types))

run()
```
